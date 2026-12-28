/* A client of libteec for the test TA of Verusty, or with `optee` for two TAs that come with OP-TEE.
 *
 *   verusty-client verusty|verusty-ffa|optee [CASE...]    all cases, or only these. With -ffa Linux's driver uses FF-A
 *   verusty-client measure                    what a round trip to the service costs
 *   verusty-client kexec                      starts /boot/Image with /boot/initrd in place of the running kernel
 *
 * run-qemu.py --client builds it, puts it into the guest, and knows the names of the cases. docs/TESTING.md says
 * what they are about. The commands of the test TA are in docs/TA.md. */
#define _GNU_SOURCE
#include "teec.h"

#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/reboot.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { PAGE = 4096, MB = 1 << 20 };

static const TEEC_UUID TEST_TA = { 0xbd109f21, 0x175f, 0x439b, { 0xa7, 0x58, 0x04, 0xff, 0x04, 0xd4, 0xa2, 0x84 } };
static const TEEC_UUID HELLO_WORLD = { 0x8aaaf200, 0x2450, 0x11e4, { 0xab, 0xe2, 0, 2, 0xa5, 0xd5, 0xc5, 0x1b } };
/* Computes the digests of buffers, for the tests of OP-TEE. */
static const TEEC_UUID CRYPT = { 0xcb3e5ba0, 0xadf1, 0x11e0, { 0x99, 0x8b, 0, 2, 0xa5, 0xd5, 0xc5, 0x1b } };
/* Tests of OP-TEE inside of its kernel. All that is used here is that it asks for a larger buffer. */
static const TEEC_UUID INVOKE_TESTS = { 0xd96a5b40, 0xc3e5, 0x21e3, { 0x87, 0x94, 0x10, 2, 0xa5, 0xd5, 0xc6, 0x1b } };
static const TEEC_UUID NOBODY = { 0x6e777465, 0x7374, 0x4000, { 0x80, 0, 'n', 'o', 'b', 'o', 'd', 'y' } };

/* Commands of the test TA. */
enum { ADD, INVERT, INVERT_IN_PLACE, DESCRIBE, SPIN, SESSION, ECHO, HOSTILE, MEASURE };
enum { HELLO_INCREMENT = 0, CRYPT_SHA256 = 2, TESTS_COPY_FROM_SECURE = 5 };

/* The control: these cases run against OP-TEE. */
static bool optee;
/* Linux reaches Verusty by FF-A. */
static bool ffa;
static int cores;
static TEEC_Context context;
/* The case that is running has failed. */
static bool failed;

static void note(const char *format, ...)
{
	va_list list;
	va_start(list, format);
	printf("client: note ");
	vprintf(format, list);
	printf("\n");
	va_end(list);
}

/* Fails the case with a note unless the condition holds. */
#define CHECK(condition, ...) ((condition) || (failed = true, note(__VA_ARGS__), false))

typedef struct {
	TEEC_Result ret;
	uint32_t origin;
} answer;

static bool is(const char *what, answer got, uint32_t ret, uint32_t origin)
{
	return CHECK(got.ret == ret && got.origin == origin, "%s: %#x from %u, expected %#x from %u", what, got.ret,
		     got.origin, ret, origin);
}

static bool good(const char *what, answer got)
{
	return is(what, got, TEEC_SUCCESS, TEEC_ORIGIN_TRUSTED_APP);
}

static answer open_as(TEEC_Session *session, const TEEC_UUID *uuid, TEEC_Operation *operation)
{
	answer a = { 0, 0x99 };
	a.ret = TEEC_OpenSession(&context, session, uuid, TEEC_LOGIN_PUBLIC, NULL, operation, &a.origin);
	return a;
}

static answer invoke(TEEC_Session *session, uint32_t command, TEEC_Operation *operation)
{
	answer a = { 0, 0x99 };
	a.ret = TEEC_InvokeCommand(session, command, operation, &a.origin);
	return a;
}

/* A session with the TA that has values, or with the one that has buffers. For Verusty both are the same. */
static bool open_values(TEEC_Session *session)
{
	return good("open", open_as(session, optee ? &HELLO_WORLD : &TEST_TA, NULL));
}

static bool open_memory(TEEC_Session *session)
{
	return good("open", open_as(session, optee ? &CRYPT : &TEST_TA, NULL));
}

static double now(void)
{
	struct timespec t;
	clock_gettime(CLOCK_MONOTONIC, &t);
	return t.tv_sec + t.tv_nsec / 1e9;
}

/* A command with values, whose answer shows that the TA got them and that its own came back. */
static bool add(TEEC_Session *session, uint32_t a, uint32_t b)
{
	TEEC_Operation o = { .paramTypes = TEEC_VALUE_INOUT };
	o.params[0].value.a = a;
	o.params[0].value.b = b;
	if (!good("add", invoke(session, optee ? HELLO_INCREMENT : ADD, &o)))
		return false;
	uint32_t want_a = optee ? a + 1 : a + b, want_b = optee ? b : a - b;
	uint32_t got_a = o.params[0].value.a, got_b = o.params[0].value.b;
	return CHECK(got_a == want_a && got_b == want_b, "%#x and %#x became %#x and %#x", a, b, got_a, got_b);
}

/* ---- What a TA does with a buffer: the test TA inverts it, the one of OP-TEE makes a digest. */

static uint32_t memory_command(void)
{
	return optee ? CRYPT_SHA256 : INVERT;
}

static size_t output_size(size_t input)
{
	return optee ? 32 : input;
}

/* What it has to be, worked out here. */
static void expected_output(const uint8_t *input, size_t size, uint8_t *output)
{
	if (!optee) {
		for (size_t i = 0; i < size; i++)
			output[i] = ~input[i];
		return;
	}
	FILE *file = fopen("/tmp/input", "w");
	if (!file || fwrite(input, 1, size, file) != size || fclose(file))
		exit(1);
	file = popen("sha256sum /tmp/input", "r");
	for (int i = 0; i < 32; i++) {
		unsigned byte;
		if (!file || fscanf(file, "%2x", &byte) != 1)
			exit(1);
		output[i] = byte;
	}
	pclose(file);
}

static void fill(uint8_t *to, size_t size, uint32_t seed)
{
	for (size_t i = 0; i < size; i++) {
		seed = seed * 1103515245 + 12345;
		to[i] = seed >> 16;
	}
}

/* The output is right, and the bytes around it, of which there are `around`, still hold 0xee. */
static bool check_output(const char *what, const uint8_t *input, size_t size, const uint8_t *output, size_t around)
{
	size_t length = output_size(size);
	uint8_t *want = malloc(length + 1);
	expected_output(input, size, want);
	size_t bad = 0;
	while (bad < length && output[bad] == want[bad])
		bad++;
	CHECK(bad == length, "%s of %zu bytes: byte %zu of the output is wrong", what, size, bad);
	for (size_t i = 0; i < around; i++)
		if (!CHECK(output[-1 - (long)i] == 0xee && output[length + i] == 0xee, "%s of %zu bytes: byte %zu next to the output changed",
			   what, size, i))
			break;
	free(want);
	return !failed;
}

/* ---- The cases */

static void open_close(void)
{
	for (int i = 0; i < 5; i++) {
		TEEC_Session s;
		if (!open_values(&s))
			return;
		add(&s, 40 + i, 2);
		TEEC_CloseSession(&s);
	}
}

static void unknown_ta(void)
{
	TEEC_Session s;
	is("open", open_as(&s, &NOBODY, NULL), TEEC_ERROR_ITEM_NOT_FOUND, TEEC_ORIGIN_TEE);
	/* One bit off. */
	TEEC_UUID uuid = optee ? HELLO_WORLD : TEST_TA;
	uuid.clockSeqAndNode[7] ^= 1;
	is("open", open_as(&s, &uuid, NULL), TEEC_ERROR_ITEM_NOT_FOUND, TEEC_ORIGIN_TEE);
}

static void values(void)
{
	static const uint32_t some[] = { 0, 1, 2, 0x7fffffff, 0x80000000, 0xffffffff, 0x0e100000, 0x12345678 };
	TEEC_Session s;
	if (!open_values(&s))
		return;
	for (int i = 0; i < 64; i++)
		add(&s, some[i / 8], some[i % 8]);
	TEEC_CloseSession(&s);
}

static void wrong_command(void)
{
	static const uint32_t some[] = { 0x7f, 0x8000, 0x7fffffff, 0x80000000, 0xffffffff };
	TEEC_Session s;
	if (!open_values(&s))
		return;
	for (int i = 0; i < 5; i++)
		is("unknown command", invoke(&s, some[i], NULL), TEEC_ERROR_BAD_PARAMETERS, TEEC_ORIGIN_TRUSTED_APP);
	TEEC_Operation o = { .paramTypes = TEEC_VALUE_INPUT };
	is("wrong types", invoke(&s, 0, &o), TEEC_ERROR_BAD_PARAMETERS, TEEC_ORIGIN_TRUSTED_APP);
	o.paramTypes = TEEC_PARAM_TYPES(TEEC_VALUE_INOUT, 0, 0, TEEC_VALUE_OUTPUT);
	is("one type too many", invoke(&s, 0, &o), TEEC_ERROR_BAD_PARAMETERS, TEEC_ORIGIN_TRUSTED_APP);
	is("no types", invoke(&s, 0, NULL), TEEC_ERROR_BAD_PARAMETERS, TEEC_ORIGIN_TRUSTED_APP);
	add(&s, 1, 1);
	TEEC_CloseSession(&s);
}

enum { MOST_SESSIONS = 16 };

/* Verusty has room for 16. If somebody has left one open, this notices as well. */
static void many_sessions(void)
{
	int count = optee ? 6 : MOST_SESSIONS;
	TEEC_Session s[MOST_SESSIONS], more;
	for (int round = 0; round < 2; round++) {
		int open = 0;
		while (open < count && open_values(&s[open]))
			open++;
		if (!optee && open == count)
			is("one session more", open_as(&more, &TEST_TA, NULL), TEEC_ERROR_OUT_OF_MEMORY, TEEC_ORIGIN_TEE);
		for (int i = open - 1; i >= 0; i--)
			add(&s[i], i, 7);
		/* In another order, with uses in between. One place is used anew. */
		for (int i = 0; i < open; i++) {
			int j = (i * 5 + 2) % count;
			if (j >= open)
				continue;
			add(&s[j], j, 9);
			TEEC_CloseSession(&s[j]);
			if (i == 0 && open_values(&more)) {
				add(&more, 1, 2);
				TEEC_CloseSession(&more);
			}
		}
	}
}

/* One call with buffers that libteec registers for this call only. */
static bool transform(TEEC_Session *s, uint8_t *input, size_t size, uint8_t *output, size_t room)
{
	TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_MEMREF_TEMP_INPUT, TEEC_MEMREF_TEMP_OUTPUT, 0, 0) };
	o.params[0].tmpref.buffer = input;
	o.params[0].tmpref.size = size;
	o.params[1].tmpref.buffer = output;
	o.params[1].tmpref.size = room;
	if (!good("buffers", invoke(s, memory_command(), &o)))
		return false;
	size_t want = optee ? room : size;
	return CHECK(o.params[1].tmpref.size == want, "%zu bytes in %zu: the output has %zu", size, room, o.params[1].tmpref.size);
}

/* Sizes and places around the ends of pages. */
static void temporary_memory(void)
{
	static const size_t sizes[] = { 1, 7, 64, 4095, 4096, 4097, 12288, 20000 };
	static const size_t places[] = { 0, 1, 100, 4095 };
	static uint8_t input[8 * PAGE] __attribute__((aligned(PAGE))), output[8 * PAGE] __attribute__((aligned(PAGE)));
	TEEC_Session s;
	if (!open_memory(&s))
		return;
	for (int i = 0; i < 32 && !failed; i++) {
		size_t size = sizes[i / 4], at = places[i % 4];
		fill(input, sizeof(input), i);
		memset(output, 0xee, sizeof(output));
		uint8_t *out = output + PAGE + 3 * at % PAGE;
		if (transform(&s, input + at, size, out, output_size(size)))
			check_output("buffer", input + at, size, out, 64);
	}
	TEEC_CloseSession(&s);
}

/* Parts of one registered buffer, for input and for output. */
static void registered_memory(void)
{
	TEEC_Session s;
	TEEC_SharedMemory m = { .size = 5 * PAGE, .flags = TEEC_MEM_INPUT | TEEC_MEM_OUTPUT };
	if (!CHECK(!TEEC_AllocateSharedMemory(&context, &m), "no shared memory") || !open_memory(&s))
		return;
	uint8_t *b = m.buffer;
	static const struct { size_t in, size, out; } parts[] = {
		{ 0, 100, 200 }, { 200, 100, 64 }, { PAGE - 50, 100, 3 * PAGE - 50 }, { 3 * PAGE, 2 * PAGE - 64, 64 },
		{ 5 * PAGE - 1, 1, PAGE }, { 7, 2 * PAGE, 2 * PAGE + 100 },
	};
	for (size_t i = 0; i < sizeof(parts) / sizeof(*parts); i++) {
		size_t size = parts[i].size;
		uint8_t *input = b + parts[i].in, *output = b + parts[i].out;
		memset(b, 0xee, m.size);
		fill(input, size, i);
		TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_MEMREF_PARTIAL_INPUT, TEEC_MEMREF_PARTIAL_OUTPUT, 0, 0) };
		o.params[0].memref.parent = &m;
		o.params[0].memref.offset = parts[i].in;
		o.params[0].memref.size = size;
		o.params[1].memref.parent = &m;
		o.params[1].memref.offset = parts[i].out;
		o.params[1].memref.size = output_size(size);
		if (good("parts", invoke(&s, memory_command(), &o)))
			check_output("part", input, size, output, 32);
	}
	/* All of it, as input and at the same time as output. Only the test TA has a command for that. */
	if (!optee) {
		fill(b, m.size, 77);
		uint8_t *want = malloc(m.size);
		expected_output(b, m.size, want);
		TEEC_Operation o = { .paramTypes = TEEC_MEMREF_WHOLE };
		o.params[0].memref.parent = &m;
		good("in place", invoke(&s, INVERT_IN_PLACE, &o));
		CHECK(!memcmp(b, want, m.size), "in place: wrong output");
		free(want);
	}
	TEEC_CloseSession(&s);
	TEEC_ReleaseSharedMemory(&m);
}

/* The same bytes as input and as output, in two parameters. */
static void one_buffer_twice(void)
{
	TEEC_Session s;
	static uint8_t b[2 * PAGE], input[2 * PAGE];
	if (!open_memory(&s))
		return;
	for (size_t size = 500; size <= 2 * PAGE - 64; size += 1500) {
		memset(b, 0xee, sizeof(b));
		fill(b + 32, size, size);
		memcpy(input, b, sizeof(b));
		if (transform(&s, b + 32, size, b + 32, size)) {
			/* A digest leaves the rest of the input. */
			if (optee)
				memset(b + 32 + 32, 0xee, 32);
			check_output("one buffer", input + 32, size, b + 32, 32);
		}
	}
	TEEC_CloseSession(&s);
}

static void empty_memory(void)
{
	TEEC_Session s;
	uint8_t input[4] = { 1, 2, 3, 4 }, output[128];
	if (!open_memory(&s))
		return;
	memset(output, 0xee, sizeof(output));
	if (transform(&s, input, 0, output + 48, output_size(0)))
		check_output("nothing", input, 0, output + 48, 48);
	/* NULL is the same with size 0, and libteec refuses it with another. */
	memset(output, 0xee, sizeof(output));
	if (transform(&s, NULL, 0, output + 48, output_size(0)))
		check_output("NULL", input, 0, output + 48, 48);
	TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_MEMREF_TEMP_INPUT, TEEC_MEMREF_TEMP_OUTPUT, 0, 0) };
	o.params[0].tmpref.size = 16;
	o.params[1].tmpref.buffer = output;
	o.params[1].tmpref.size = sizeof(output);
	is("NULL with a size", invoke(&s, memory_command(), &o), TEEC_ERROR_BAD_PARAMETERS, TEEC_ORIGIN_API);
	TEEC_CloseSession(&s);
}

static void short_buffer(void)
{
	TEEC_Session s;
	uint8_t input[300], output[300];
	if (!good("open", open_as(&s, optee ? &INVOKE_TESTS : &TEST_TA, NULL)))
		return;
	fill(input, sizeof(input), 5);
	for (size_t room = 0; room < sizeof(input); room += 13) {
		memset(output, 0xee, sizeof(output));
		TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_MEMREF_TEMP_INPUT, TEEC_MEMREF_TEMP_OUTPUT, 0, 0) };
		o.params[0].tmpref.buffer = input;
		o.params[0].tmpref.size = sizeof(input);
		o.params[1].tmpref.buffer = output;
		o.params[1].tmpref.size = room;
		is("too small", invoke(&s, optee ? TESTS_COPY_FROM_SECURE : INVERT, &o), TEEC_ERROR_SHORT_BUFFER,
		   TEEC_ORIGIN_TRUSTED_APP);
		size_t size = o.params[1].tmpref.size;
		CHECK(size == sizeof(input), "%zu bytes: the TA wants %zu", room, size);
		for (size_t i = 0; i < sizeof(output); i++)
			if (!CHECK(output[i] == 0xee, "%zu bytes: byte %zu was written", room, i))
				break;
	}
	TEEC_CloseSession(&s);
}

/* Up to 2 MB, from the start of the first page. */
static void large_memory(void)
{
	TEEC_Session s;
	uint8_t *input = mmap(NULL, 3 * MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	uint8_t *output = mmap(NULL, 3 * MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	if (!CHECK(input != MAP_FAILED && output != MAP_FAILED, "no memory") || !open_memory(&s))
		return;
	fill(input, 3 * MB, 3);
	memset(output, 0xee, 3 * MB);
	if (transform(&s, input + 5, 2 * MB - 5, output + PAGE + 5, output_size(2 * MB - 5)))
		check_output("large buffer", input + 5, 2 * MB - 5, output + PAGE + 5, 64);
	if (!optee) {
		TEEC_Operation o = { .paramTypes = TEEC_MEMREF_TEMP_INOUT };
		for (int i = 0; i < 2; i++) {
			/* One byte too much, once because of the size and once because of the place. */
			o.params[0].tmpref.buffer = input + i;
			o.params[0].tmpref.size = 2 * MB + 1 - i;
			is("more than 2 MB", invoke(&s, INVERT_IN_PLACE, &o), TEEC_ERROR_OUT_OF_MEMORY, TEEC_ORIGIN_TEE);
		}
	}
	TEEC_CloseSession(&s);
	munmap(input, 3 * MB);
	munmap(output, 3 * MB);
}

/* ---- Long calls, which interrupts of Linux stop many times */

/* How much work takes about 0.2 s. */
static uint32_t units;
static TEEC_SharedMemory work_memory;

/* Computes for a while. The result depends on the amount only, so a register that was lost on the way shows. */
static bool work(TEEC_Session *s, uint32_t amount, uint32_t *result)
{
	if (!optee) {
		TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_VALUE_INPUT, TEEC_VALUE_OUTPUT, 0, 0) };
		o.params[0].value.a = amount;
		if (!good("spin", invoke(s, SPIN, &o)))
			return false;
		*result = o.params[1].value.a;
		return CHECK(o.params[1].value.b == 1, "the TA saw a wrong register, b is %#x", o.params[1].value.b);
	}
	uint32_t digest[8];
	TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_MEMREF_PARTIAL_INPUT, TEEC_MEMREF_TEMP_OUTPUT, 0, 0) };
	o.params[0].memref.parent = &work_memory;
	o.params[0].memref.size = amount * (64 << 10);
	o.params[1].tmpref.buffer = digest;
	o.params[1].tmpref.size = sizeof(digest);
	if (!good("digest", invoke(s, CRYPT_SHA256, &o)))
		return false;
	*result = digest[0];
	return true;
}

static bool register_work_memory(void)
{
	if (!optee)
		return true;
	work_memory = (TEEC_SharedMemory){ .size = 2 * MB, .flags = TEEC_MEM_INPUT };
	/* The heap of OP-TEE may be full while many clients begin at once. */
	int tries = 0;
	while (TEEC_AllocateSharedMemory(&context, &work_memory))
		if (!CHECK(++tries < 200, "no shared memory"))
			return false;
		else
			usleep(100000);
	fill(work_memory.buffer, work_memory.size, 99);
	return true;
}

static void find_units(void)
{
	TEEC_Session s;
	uint32_t result;
	if (!open_memory(&s))
		return;
	for (units = 1; units < (optee ? 32 : 1 << 16); units *= 2) {
		double start = now();
		if (!work(&s, units, &result))
			break;
		if (now() - start > 0.15)
			break;
	}
	note("%u units of work take a while", units);
	TEEC_CloseSession(&s);
}

static pid_t start_child(void)
{
	fflush(stdout);
	pid_t child = fork();
	if (child < 0)
		exit(1);
	if (!child)
		prctl(PR_SET_PDEATHSIG, SIGKILL);
	return child;
}

/* A client of its own. The one that it was copied from keeps its sessions. */
static void start_client(void)
{
	failed = false;
	if (!CHECK(!TEEC_InitializeContext(NULL, &context), "no context") || !register_work_memory())
		_exit(1);
}

static void allow(pid_t process, int core)
{
	cpu_set_t set;
	CPU_ZERO(&set);
	for (int c = 0; c < cores; c++)
		if (core < 0 || c == core)
			CPU_SET(c, &set);
	if (sched_setaffinity(process, sizeof(set), &set))
		_exit(1);
}

/* While it waits for the TA, something else pushes this process from core to core. */
static void moving_client(void)
{
	TEEC_Session s;
	uint32_t want, got;
	unsigned moves = 0;
	if (!open_memory(&s))
		return;
	if (!work(&s, units, &want))
		return;
	pid_t me = getpid(), pusher = -1;
	volatile unsigned *pushed = mmap(NULL, PAGE, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
	if (cores > 1 && !(pusher = start_child()))
		for (int core = 0;; core = (core + 1) % cores) {
			/* Comes back when the process is there, also if that is inside of a call. */
			allow(me, core);
			++*pushed;
			usleep(3000);
		}
	for (int i = 0; i < 12 && !failed; i++) {
		unsigned before = *pushed;
		if (work(&s, units, &got))
			CHECK(got == want, "round %d: the result is %#x, not %#x", i, got, want);
		moves += *pushed - before;
	}
	if (pusher > 0) {
		kill(pusher, SIGKILL);
		waitpid(pusher, NULL, 0);
		allow(me, -1);
		note("moved %u times during 12 calls", moves);
		CHECK(moves >= 24, "that is not enough");
	}
	TEEC_CloseSession(&s);
}

/* Long and short calls in sessions of its own. With Verusty one session is enough, and there are not many. */
static void use_ta(int number)
{
	TEEC_Session s, other, *v = optee ? &other : &s;
	uint32_t want = 0, got;
	start_client();
	for (int round = 0; round < 6 && !failed; round++) {
		if (!open_memory(&s))
			break;
		if (optee && !open_values(v)) {
			TEEC_CloseSession(&s);
			break;
		}
		if (work(&s, units / 8 + 1, &got)) {
			CHECK(!round || got == want, "client %d: the result is %#x, not %#x", number, got, want);
			want = got;
		}
		for (int i = 0; i < 10; i++)
			add(v, number * 1000 + i, round);
		TEEC_CloseSession(&s);
		if (optee)
			TEEC_CloseSession(v);
	}
	fflush(stdout);
	_exit(failed);
}

static void clients(int count)
{
	pid_t child[16];
	int status;
	for (int i = 0; i < count; i++)
		if (!(child[i] = start_child()))
			use_ta(i);
	for (int i = 0; i < count; i++)
		CHECK(waitpid(child[i], &status, 0) == child[i] && status == 0, "client %d ended with %#x", i, status);
}

static void two_clients(void)
{
	clients(2);
}

/* Verusty has 8 threads and 16 sessions. So here some calls wait in Linux and some in the TEE. */
static void more_clients_than_threads(void)
{
	clients(12);
}

/* A client that dies in a call. The call runs to its end, and then Linux closes the session. */
static void killed_client(void)
{
	for (int i = 0; i < 5; i++) {
		int ready[2], status;
		char byte;
		if (pipe(ready))
			exit(1);
		pid_t child = start_child();
		if (!child) {
			TEEC_Session s[2];
			uint32_t result;
			start_client();
			if (!open_memory(&s[0]) || !open_memory(&s[1]) || write(ready[1], "x", 1) != 1)
				_exit(1);
			for (;;)
				work(&s[0], units, &result);
		}
		close(ready[1]);
		CHECK(read(ready[0], &byte, 1) == 1, "the client did not start");
		close(ready[0]);
		usleep(20000 + 37000 * i);
		kill(child, SIGKILL);
		CHECK(waitpid(child, &status, 0) == child && WIFSIGNALED(status), "the client ended with %#x", status);
	}
	/* Needs all sessions. */
	many_sessions();
}

/* ---- What only the test TA can show */

/* The number of the physical page, or 0 if Linux does not say. */
static uint64_t frame_of(int pagemap, const char *page)
{
	uint64_t entry;
	if (pread(pagemap, &entry, sizeof(entry), (uintptr_t)page / PAGE * sizeof(entry)) != sizeof(entry) || !(entry >> 63))
		return 0;
	return entry & ((1ull << 55) - 1);
}

/* Memory for buffers of two pages that are not neighbours, or the second one comes first: by FF-A neighbours would be one
 * range, which needs no place in the table. What Linux hands out can be either. */
static char *torn_memory(size_t buffers)
{
	int file = memfd_create("torn", 0), pagemap = open("/proc/self/pagemap", O_RDONLY);
	size_t all = 2 * buffers * PAGE;
	if (file < 0 || pagemap < 0 || ftruncate(file, all))
		return NULL;
	char *memory = mmap(NULL, all, PROT_READ | PROT_WRITE, MAP_SHARED, file, 0);
	if (memory == MAP_FAILED)
		return NULL;
	for (size_t at = 0; at < all; at += PAGE)
		memory[at] = 1;
	for (size_t at = 0; at < all; at += 2 * PAGE) {
		uint64_t first = frame_of(pagemap, memory + at), second = frame_of(pagemap, memory + at + PAGE);
		if (!first || !second)
			return NULL;
		if (second != first + 1)
			continue;
		for (int i = 0; i < 2; i++) {
			char *page = memory + at + i * PAGE;
			if (mmap(page, PAGE, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, file, at + (1 - i) * PAGE) != page)
				return NULL;
			page[0] = 1;
		}
	}
	close(pagemap);
	close(file);
	return memory;
}

/* A process registers buffers of one or two pages until the TEE has no more places for them, and dies with sessions open.
 * Linux registers memory for its own messages too. If it could not, it would lose the sessions that it has to close. */
static int many_buffers(size_t pages)
{
	enum { MOST = 1000 };
	int ready[2], status, count = 0;
	if (pipe(ready))
		exit(1);
	pid_t child = start_child();
	if (!child) {
		static TEEC_SharedMemory m[MOST];
		TEEC_Session s[4];
		size_t size = pages * PAGE;
		/* Pages of a buffer of one cannot be apart. */
		char *memory = pages == 1 ? aligned_alloc(PAGE, MOST * PAGE) : torn_memory(MOST);
		if (!memory)
			_exit(1);
		for (size_t n = 0; n < MOST; n++)
			memory[n * size] = 1;
		start_client();
		while (count < MOST) {
			m[count] = (TEEC_SharedMemory){ .buffer = memory + count * size, .size = size, .flags = TEEC_MEM_INPUT };
			if (TEEC_RegisterSharedMemory(&context, &m[count]))
				break;
			/* If the TEE refuses, libteec tries once more, with a buffer of its own. Its pages can be neighbours by chance. */
			if (SHADOW_BUFFER(&m[count])) {
				TEEC_ReleaseSharedMemory(&m[count]);
				break;
			}
			count++;
		}
		for (int i = 0; i < 4; i++)
			if (!open_values(&s[i]) || !add(&s[i], i, 1))
				_exit(1);
		if (write(ready[1], &count, sizeof(count)) != sizeof(count))
			_exit(1);
		for (;;)
			pause();
	}
	close(ready[1]);
	if (CHECK(read(ready[0], &count, sizeof(count)) == sizeof(count), "the client could not fill the table"))
		clients(12);
	else
		count = 0;
	close(ready[0]);
	kill(child, SIGKILL);
	CHECK(waitpid(child, &status, 0) == child && WIFSIGNALED(status), "the client ended with %#x", status);
	/* Needs all sessions. */
	many_sessions();
	note("%d buffers of %zu pages", count, pages);
	return count;
}

static void no_more_buffers(void)
{
	int count = many_buffers(2);
	CHECK(count >= 100 && count < 256, "%d buffers, so the table is not full", count);
}

/* By SMC these would fill the table, and nobody could send a message. By FF-A they need no place in it. */
static void many_small_buffers(void)
{
	int count = many_buffers(1);
	CHECK(count == 1000, "only %d buffers", count);
}

/* All kinds of parameters, and what of them reaches the TA. */
static void describe(void)
{
	TEEC_Session s;
	TEEC_SharedMemory m = { .size = 2 * PAGE, .flags = TEEC_MEM_INPUT | TEEC_MEM_OUTPUT };
	if (!CHECK(!TEEC_AllocateSharedMemory(&context, &m), "no shared memory") || !open_memory(&s))
		return;
	srand(1);
	for (int round = 0; round < 400 && !failed; round++) {
		TEEC_Operation o = { 0 };
		uint32_t types = 0, pointers = 0;
		size_t size[4] = { 0 };
		for (int i = 0; i < 4; i++) {
			int kind = rand() % 11, type = kind;
			TEEC_Parameter *p = &o.params[i];
			if (kind < 4) {
				p->value.a = rand();
				p->value.b = rand();
			} else if (kind < 7) {
				/* 5, 6 and 7, in registered memory, sometimes empty. */
				type = kind + 1;
				p->memref.parent = &m;
				p->memref.offset = rand() % PAGE;
				p->memref.size = size[i] = rand() % 4 ? rand() % PAGE : 0;
				pointers |= 1 << i;
			} else if (kind < 10) {
				type = kind - 2;
			} else {
				type = 0;
			}
			o.paramTypes |= (kind >= 4 && kind < 7 ? type + 8 : type) << (4 * i);
			types |= type << (4 * i);
		}
		TEEC_Operation sent = o;
		good("describe", invoke(&s, DESCRIBE, &o));
		for (int i = 0; i < 4; i++) {
			uint32_t type = types >> (4 * i) & 15;
			TEEC_Parameter *p = &o.params[i], *q = &sent.params[i];
			if (type == 1)
				CHECK(p->value.a == q->value.a && p->value.b == q->value.b, "types %#x: input %d changed", types, i);
			else if (type == 2 || type == 3)
				CHECK(p->value.a == types && p->value.b == pointers, "types %#x with pointers %#x: the TA saw %#x and %#x",
				      types, pointers, p->value.a, p->value.b);
			else if (type > 5)
				CHECK((pointers >> i & 1 ? p->memref.size : p->tmpref.size) == size[i], "types %#x: size %d changed", types, i);
		}
	}
	TEEC_CloseSession(&s);
	TEEC_ReleaseSharedMemory(&m);
}

/* The number of the session and that of the call, as the TA counts them. */
static bool session_words(TEEC_Session *s, uint32_t *session, uint32_t *calls)
{
	TEEC_Operation o = { .paramTypes = TEEC_VALUE_OUTPUT };
	if (!good("session", invoke(s, SESSION, &o)))
		return false;
	*session = o.params[0].value.a;
	*calls = o.params[0].value.b;
	return true;
}

/* The word of each session comes back with each of its calls. The TA lives until the last session is closed. */
static void session_word(void)
{
	TEEC_Session s[3];
	uint32_t word, calls, first[3];
	for (int round = 0; round < 2; round++) {
		for (int i = 0; i < 3; i++) {
			if (!open_memory(&s[i]))
				return;
			if (session_words(&s[i], &word, &first[i]))
				CHECK(word == i + 1u, "session %d has word %u", i, word);
		}
		for (int n = 1; n < 4; n++)
			for (int i = 2; i >= 0; i--)
				if (session_words(&s[i], &word, &calls))
					CHECK(word == i + 1u && calls == first[i] + n, "session %d has word %u and %u calls, first %u", i, word,
					      calls, first[i]);
		for (int i = 0; i < 3; i++)
			TEEC_CloseSession(&s[i]);
	}
}

static void refused_open(void)
{
	TEEC_Session s;
	for (int i = 0; i < MOST_SESSIONS + 1; i++) {
		TEEC_Operation o = { .paramTypes = TEEC_VALUE_INPUT };
		o.params[0].value.a = 1;
		is("open that the TA refuses", open_as(&s, &TEST_TA, &o), TEEC_ERROR_ACCESS_DENIED, TEEC_ORIGIN_TRUSTED_APP);
	}
	if (open_memory(&s))
		TEEC_CloseSession(&s);
}

/* Through the service, which inverts. */
static void echo(void)
{
	static const size_t sizes[] = { 0, 1, 63, 64, 1000, 4095, 4096 };
	static uint8_t input[2 * PAGE], output[2 * PAGE];
	TEEC_Session s;
	if (!open_memory(&s))
		return;
	for (int i = 0; i < 7; i++) {
		size_t size = sizes[i];
		fill(input, sizeof(input), i);
		memset(output, 0xee, sizeof(output));
		TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_MEMREF_TEMP_INPUT, TEEC_MEMREF_TEMP_OUTPUT, 0, 0) };
		o.params[0].tmpref.buffer = input + 9;
		o.params[0].tmpref.size = size;
		o.params[1].tmpref.buffer = output + 100;
		o.params[1].tmpref.size = size;
		if (good("echo", invoke(&s, ECHO, &o))) {
			CHECK(o.params[1].tmpref.size == size, "echo of %zu bytes has %zu", size, o.params[1].tmpref.size);
			check_output("echo", input + 9, size, output + 100, 64);
		}
	}
	TEEC_CloseSession(&s);
}

/* The TA attacks the kernel or itself. */
static answer hostile(TEEC_Session *s, uint32_t attempt, uint32_t *result)
{
	uint8_t input[64] = "input";
	TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_VALUE_INPUT, TEEC_MEMREF_TEMP_INPUT, TEEC_VALUE_OUTPUT, 0) };
	o.params[0].value.a = attempt;
	o.params[1].tmpref.buffer = input;
	o.params[1].tmpref.size = sizeof(input);
	o.params[2].value.a = 0xa5a5;
	o.params[2].value.b = 0x5a5a;
	answer a = invoke(s, HOSTILE, &o);
	*result = o.params[2].value.b;
	/* libteec sends zeros for a pure output, and takes what is there after the call. */
	if (a.ret)
		CHECK(!o.params[2].value.a && !o.params[2].value.b, "attempt %u: an output after a crash", attempt);
	return a;
}

/* System calls that must give an error, after which the TA goes on. */
static void bad_system_calls(void)
{
	static const uint32_t want[] = {
		TEEC_ERROR_ACCESS_DENIED, TEEC_ERROR_ACCESS_DENIED, TEEC_ERROR_ACCESS_DENIED, TEEC_ERROR_ACCESS_DENIED,
		TEEC_ERROR_ACCESS_DENIED, TEEC_ERROR_BAD_PARAMETERS, TEEC_ERROR_NOT_SUPPORTED, TEEC_ERROR_ACCESS_DENIED,
		TEEC_ERROR_ACCESS_DENIED, TEEC_ERROR_NOT_SUPPORTED,
	};
	TEEC_Session s;
	uint32_t got, word, calls;
	if (!open_memory(&s))
		return;
	for (int i = 0; i < 10; i++) {
		if (good("bad system call", hostile(&s, i, &got)))
			CHECK(got == want[i], "system call %d gave %#x, not %#x", i, got, want[i]);
		if (session_words(&s, &word, &calls))
			CHECK(word == 1, "after system call %d the session has word %u", i, word);
	}
	TEEC_CloseSession(&s);
}

enum { FIRST_CRASH = 16, LAST_CRASH = 37 };

/* Each kind of crash. Then the session is dead, and a new one gets a new instance of the TA. */
static void crashes(void)
{
	TEEC_Session s, after;
	uint32_t result, word, calls;
	for (int i = FIRST_CRASH; i <= LAST_CRASH; i++) {
		if (!open_memory(&s))
			return;
		if (!is("crash", hostile(&s, i, &result), TEEC_ERROR_TARGET_DEAD, TEEC_ORIGIN_TEE))
			note("that was crash %d", i);
		is("invoke after a crash", hostile(&s, 0, &result), TEEC_ERROR_TARGET_DEAD, TEEC_ORIGIN_TEE);
		/* Before and after the dead one is closed. */
		if (open_memory(&after)) {
			if (session_words(&after, &word, &calls))
				CHECK(word == 1, "after crash %d a new session has word %u", i, word);
			add(&after, i, 1);
		}
		TEEC_CloseSession(&s);
		add(&after, i, 2);
		TEEC_CloseSession(&after);
	}
}

/* The other sessions of a TA that crashes: invoke says that it is dead, close works, and new ones are not touched. */
static void crash_beside_others(void)
{
	TEEC_Session s[5], fresh[2];
	uint32_t result, word, calls;
	for (int round = 0; round < 3; round++) {
		for (int i = 0; i < 5; i++)
			if (!open_memory(&s[i]))
				return;
		is("crash", hostile(&s[2], FIRST_CRASH + round, &result), TEEC_ERROR_TARGET_DEAD, TEEC_ORIGIN_TEE);
		is("another session", invoke(&s[0], SESSION, NULL), TEEC_ERROR_TARGET_DEAD, TEEC_ORIGIN_TEE);
		TEEC_CloseSession(&s[1]);
		for (int i = 0; i < 2; i++)
			if (!open_memory(&fresh[i]))
				return;
		for (int i = 3; i < 5; i++)
			is("another session, later", invoke(&s[i], SESSION, NULL), TEEC_ERROR_TARGET_DEAD, TEEC_ORIGIN_TEE);
		for (int i = 0; i < 2; i++)
			if (session_words(&fresh[i], &word, &calls))
				CHECK(word == i + 1u, "new session %d has word %u", i, word);
		for (int i = 0; i < 5; i++)
			if (i != 1)
				TEEC_CloseSession(&s[i]);
		for (int i = 0; i < 2; i++) {
			add(&fresh[i], 5, i);
			TEEC_CloseSession(&fresh[i]);
		}
	}
	many_sessions();
}

/* While one client computes, another one crashes the TA again and again. Each call ends in one of two ways. */
static void crash_under_load(void)
{
	pid_t child = start_child();
	int status, dead = 0, done = 0;
	if (!child) {
		start_client();
		for (int i = 0; i < 30; i++) {
			TEEC_Session s;
			uint32_t result;
			if (!open_memory(&s))
				break;
			/* The other client may still have the TA that this call kills, but not the other way round. */
			is("crash", hostile(&s, FIRST_CRASH, &result), TEEC_ERROR_TARGET_DEAD, TEEC_ORIGIN_TEE);
			TEEC_CloseSession(&s);
		}
		_exit(failed);
	}
	while (!waitpid(child, &status, WNOHANG)) {
		TEEC_Session s;
		if (!open_memory(&s))
			break;
		for (int i = 0; i < 4; i++) {
			TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_VALUE_INPUT, TEEC_VALUE_OUTPUT, 0, 0) };
			o.params[0].value.a = units / 16 + 1;
			answer a = invoke(&s, SPIN, &o);
			if (a.ret == TEEC_ERROR_TARGET_DEAD) {
				CHECK(a.origin == TEEC_ORIGIN_TEE, "dead from %u", a.origin);
				dead++;
				break;
			}
			if (good("spin", a))
				CHECK(o.params[1].value.b == 1, "the TA saw a wrong register");
			done++;
		}
		TEEC_CloseSession(&s);
	}
	if (failed) {
		kill(child, SIGKILL);
		waitpid(child, &status, 0);
	}
	CHECK(status == 0, "the other client ended with %#x", status);
	note("%d calls were done, %d found a dead TA", done, dead);
}

/* ---- A process for each core that watches its vector registers during all cases */

#define ALL_16 "0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15"
#define ALL_32 ALL_16 ",16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31"

struct vectors {
	/* The length of a register is not known here, so they lie one after the other from the start. */
	uint8_t z[32 * 256], p[16 * 32], ffr[32];
	uint64_t fpcr, fpsr;
};

/* Loads all vector registers, computes for a while, and stores them. */
static void hold(const struct vectors *before, struct vectors *after)
{
	uint64_t fpcr, fpsr;
	asm volatile(
		".arch_extension sve\n"
		"ldr p0, [%[ffr]]\n"
		"wrffr p0.b\n"
		".irp n," ALL_32 "\n ldr z\\n, [%[z], #\\n, mul vl]\n .endr\n"
		".irp n," ALL_16 "\n ldr p\\n, [%[p], #\\n, mul vl]\n .endr\n"
		"msr fpcr, %[fpcr]\n"
		"msr fpsr, %[fpsr]\n"
		"mov x9, #0x100000\n"
		"1: subs x9, x9, #1\n"
		"b.ne 1b\n"
		"mrs %[fpcr], fpcr\n"
		"mrs %[fpsr], fpsr\n"
		"msr fpcr, xzr\n"
		".irp n," ALL_32 "\n str z\\n, [%[z2], #\\n, mul vl]\n .endr\n"
		".irp n," ALL_16 "\n str p\\n, [%[p2], #\\n, mul vl]\n .endr\n"
		"rdffr p0.b\n"
		"str p0, [%[ffr2]]\n"
		: [fpcr] "=&r"(fpcr), [fpsr] "=&r"(fpsr)
		: [z] "r"(before->z), [p] "r"(before->p), [ffr] "r"(before->ffr), [z2] "r"(after->z), [p2] "r"(after->p),
		  [ffr2] "r"(after->ffr), "[fpcr]"(before->fpcr), "[fpsr]"(before->fpsr)
		: "memory", "cc", "x9", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13",
		  "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28",
		  "v29", "v30", "v31", "p0", "p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8", "p9", "p10", "p11", "p12", "p13",
		  "p14", "p15");
	after->fpcr = fpcr;
	after->fpsr = fpsr;
}

static volatile sig_atomic_t stop;

static void on_stop(int signal)
{
	(void)signal;
	stop = 1;
}

static void watch(int core)
{
	static struct vectors before, after;
	unsigned long rounds = 0, bad = 0;
	int lengths = 0;
	/* Set before anybody can send the signal, see `start_watchers`. */
	allow(0, core);
	while (!stop) {
		/* The process may choose its vector length, up to that of the chip. Linux has to put it into ZCR_EL1. */
		int length = prctl(PR_SVE_SET_VL, 16 << rounds % 5) & PR_SVE_VL_LEN_MASK;
		lengths |= length;
		memset(&before, 0, sizeof(before));
		memset(&after, 0, sizeof(after));
		fill(before.z, 32 * length, rounds);
		fill(before.p, 16 * length / 8, ~rounds);
		/* Only the first ones may be set in this register. */
		memset(before.ffr, 0xff, rounds % (length / 8 + 1));
		before.fpcr = rounds % 4 << 22;
		before.fpsr = rounds % 32;
		hold(&before, &after);
		if (memcmp(&before, &after, sizeof(before)))
			bad++;
		rounds++;
	}
	note("core %d: %lu rounds with registers of up to %d bits, %lu bad", core, rounds, lengths ? 8 << (31 - __builtin_clz(lengths)) : 0, bad);
	fflush(stdout);
	_exit(bad || rounds < 5);
}

static pid_t watcher[64];

static void start_watchers(void)
{
	if (!(getauxval(AT_HWCAP) & 1 << 22)) {
		note("no SVE, so nobody watches the vector registers");
		failed = true;
		return;
	}
	signal(SIGTERM, on_stop);
	for (int core = 0; core < cores; core++)
		if (!(watcher[core] = start_child()))
			watch(core);
	signal(SIGTERM, SIG_DFL);
}

static void vector_registers(void)
{
	int status;
	for (int core = 0; core < cores; core++) {
		if (watcher[core])
			kill(watcher[core], SIGTERM);
		CHECK(watcher[core] && waitpid(watcher[core], &status, 0) == watcher[core] && status == 0,
		      "core %d: registers changed, or nobody watched", core);
	}
}

/* ---- */

static const struct {
	const char *name;
	void (*run)(void);
	/* Only for the test TA. */
	bool ours;
	bool only_ffa;
} cases[] = {
	/* First, while Linux has hardly any memory for messages yet. */
	{ "no_more_buffers", no_more_buffers, true },
	{ "many_small_buffers", many_small_buffers, true, true },
	{ "open_close", open_close },
	{ "unknown_ta", unknown_ta },
	{ "values", values },
	{ "wrong_command", wrong_command },
	{ "many_sessions", many_sessions },
	{ "temporary_memory", temporary_memory },
	{ "registered_memory", registered_memory },
	{ "one_buffer_twice", one_buffer_twice },
	{ "empty_memory", empty_memory },
	{ "short_buffer", short_buffer },
	{ "large_memory", large_memory },
	{ "moving_client", moving_client },
	{ "two_clients", two_clients },
	{ "more_clients_than_threads", more_clients_than_threads },
	{ "killed_client", killed_client },
	{ "describe", describe, true },
	{ "session_word", session_word, true },
	{ "refused_open", refused_open, true },
	{ "echo", echo, true },
	{ "bad_system_calls", bad_system_calls, true },
	{ "crashes", crashes, true },
	{ "crash_beside_others", crash_beside_others, true },
	{ "crash_under_load", crash_under_load, true },
	/* Last, since it looks back at all the others. */
	{ "vector_registers", vector_registers },
};

static int run_cases(char **names)
{
	int ok = 0, bad = 0;
	printf("client: begin %s\n", optee ? "optee" : ffa ? "verusty-ffa" : "verusty");
	start_watchers();
	if (register_work_memory())
		find_units();
	/* What went wrong until now counts for the first case. */
	for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
		if ((optee && cases[i].ours) || (!ffa && cases[i].only_ffa))
			continue;
		bool wanted = !*names || !strcmp(cases[i].name, "vector_registers");
		for (char **name = names; *name; name++)
			wanted |= !strcmp(*name, cases[i].name);
		if (!wanted)
			continue;
		double start = now();
		cases[i].run();
		printf("client: case %s %s %.2f s\n", cases[i].name, failed ? "failed" : "ok", now() - start);
		fflush(stdout);
		if (failed)
			bad++;
		else
			ok++;
		failed = false;
	}
	TEEC_ReleaseSharedMemory(&work_memory);
	printf("client: end ok=%d failed=%d\n", ok, bad);
	return bad != 0;
}

/* The TA counts the ticks of many rounds, so the way from Linux to the TA is not in them. The least of many tries has no
 * interrupt in it. All of it twice, so that run-qemu.py can see how much the numbers mean. */
static int measure(void)
{
	static const char *const kinds[] = { "empty system call", "service, 0 bytes", "service, 64 bytes", "service, 4096 bytes" };
	enum { ROUNDS = 100, TRIES = 30 };
	uint64_t frequency;
	TEEC_Session s;
	asm("mrs %0, cntfrq_el0" : "=r"(frequency));
	printf("client: begin measure\n");
	if (!open_memory(&s))
		return 1;
	for (int n = 0; n < 8 && !failed; n++) {
		uint32_t least = UINT32_MAX;
		for (int i = 0; i < TRIES; i++) {
			TEEC_Operation o = { .paramTypes = TEEC_PARAM_TYPES(TEEC_VALUE_INPUT, TEEC_VALUE_OUTPUT, 0, 0) };
			o.params[0].value.a = n % 4;
			o.params[0].value.b = ROUNDS;
			if (!good(kinds[n % 4], invoke(&s, MEASURE, &o)))
				break;
			if (o.params[1].value.a < least)
				least = o.params[1].value.a;
		}
		printf("client: measured %s: %.0f ns\n", kinds[n % 4], least * 1e9 / ROUNDS / frequency);
	}
	TEEC_CloseSession(&s);
	printf("client: end %s\n", failed ? "failed" : "measured");
	return failed;
}

/* run-qemu.py --kexec has put both files there. The new kernel gets the command line of this one. All clients have to be
 * gone: what they leave open in the secure world stays open. */
static int kexec(void)
{
	char line[4096];
	int kernel = open("/boot/Image", O_RDONLY), files = open("/boot/initrd", O_RDONLY), old = open("/proc/cmdline", O_RDONLY);
	ssize_t size = old < 0 ? -1 : read(old, line, sizeof line);
	if (kernel < 0 || files < 0 || size < 1) {
		perror("kexec: files");
		return 1;
	}
	/* In place of the end of the line. */
	line[size - 1] = 0;
	if (syscall(SYS_kexec_file_load, kernel, files, size, line, 0)) {
		perror("kexec: load");
		return 1;
	}
	reboot(RB_KEXEC);
	perror("kexec: start");
	return 1;
}

int main(int argc, char **argv)
{
	const char *what = argc > 1 ? argv[1] : "";
	if (!strcmp(what, "kexec"))
		return kexec();
	optee = !strcmp(what, "optee");
	ffa = !strcmp(what, "verusty-ffa");
	if (!optee && !ffa && strcmp(what, "verusty") && strcmp(what, "measure")) {
		fprintf(stderr, "usage: verusty-client verusty|verusty-ffa|optee|measure|kexec [CASE...]\n");
		return 2;
	}
	setvbuf(stdout, NULL, _IOLBF, 0);
	cores = sysconf(_SC_NPROCESSORS_ONLN);
	if (cores > 64 || TEEC_InitializeContext(NULL, &context)) {
		note("no TEE: %s", strerror(errno));
		return 1;
	}
	int result = strcmp(what, "measure") ? run_cases(argv + 2) : measure();
	TEEC_FinalizeContext(&context);
	return result;
}
