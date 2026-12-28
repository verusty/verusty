/* The client API of GlobalPlatform as libteec.so.2 provides it. Written from the specification, so that the client
 * builds without the source of libteec. What the specification leaves to the library is `imp`, which only has to be
 * large enough: at least 8, 32, 16 and 8 bytes. */
#ifndef TEEC_H
#define TEEC_H

#include <stddef.h>
#include <stdint.h>

typedef uint32_t TEEC_Result;

typedef struct {
	uint32_t timeLow;
	uint16_t timeMid;
	uint16_t timeHiAndVersion;
	uint8_t clockSeqAndNode[8];
} TEEC_UUID;

typedef struct {
	uint64_t imp[8];
} TEEC_Context;

typedef struct {
	uint64_t imp[8];
} TEEC_Session;

typedef struct {
	void *buffer;
	size_t size;
	uint32_t flags;
	uint64_t imp[8];
} TEEC_SharedMemory;

/* What libteec has allocated because it could not register the buffer itself, else 0. It is behind an int and a size_t. */
#define SHADOW_BUFFER(m) ((m)->imp[2])

typedef union {
	struct {
		void *buffer;
		size_t size;
	} tmpref;
	struct {
		TEEC_SharedMemory *parent;
		size_t size;
		size_t offset;
	} memref;
	struct {
		uint32_t a, b;
	} value;
} TEEC_Parameter;

typedef struct {
	uint32_t started;
	uint32_t paramTypes;
	TEEC_Parameter params[4];
	uint64_t imp[8];
} TEEC_Operation;

enum {
	TEEC_NONE = 0,
	TEEC_VALUE_INPUT = 1,
	TEEC_VALUE_OUTPUT = 2,
	TEEC_VALUE_INOUT = 3,
	TEEC_MEMREF_TEMP_INPUT = 5,
	TEEC_MEMREF_TEMP_OUTPUT = 6,
	TEEC_MEMREF_TEMP_INOUT = 7,
	TEEC_MEMREF_WHOLE = 0xc,
	TEEC_MEMREF_PARTIAL_INPUT = 0xd,
	TEEC_MEMREF_PARTIAL_OUTPUT = 0xe,
	TEEC_MEMREF_PARTIAL_INOUT = 0xf,
};
#define TEEC_PARAM_TYPES(p0, p1, p2, p3) ((p0) | (p1) << 4 | (p2) << 8 | (p3) << 12)

enum { TEEC_MEM_INPUT = 1, TEEC_MEM_OUTPUT = 2 };
enum { TEEC_LOGIN_PUBLIC = 0 };

#define TEEC_SUCCESS              0x00000000u
#define TEEC_ERROR_ACCESS_DENIED  0xffff0001u
#define TEEC_ERROR_BAD_PARAMETERS 0xffff0006u
#define TEEC_ERROR_ITEM_NOT_FOUND 0xffff0008u
#define TEEC_ERROR_NOT_SUPPORTED  0xffff000au
#define TEEC_ERROR_OUT_OF_MEMORY  0xffff000cu
#define TEEC_ERROR_SHORT_BUFFER   0xffff0010u
#define TEEC_ERROR_TARGET_DEAD    0xffff3024u

enum { TEEC_ORIGIN_API = 1, TEEC_ORIGIN_COMMS = 2, TEEC_ORIGIN_TEE = 3, TEEC_ORIGIN_TRUSTED_APP = 4 };

TEEC_Result TEEC_InitializeContext(const char *name, TEEC_Context *context);
void TEEC_FinalizeContext(TEEC_Context *context);
TEEC_Result TEEC_RegisterSharedMemory(TEEC_Context *context, TEEC_SharedMemory *memory);
TEEC_Result TEEC_AllocateSharedMemory(TEEC_Context *context, TEEC_SharedMemory *memory);
void TEEC_ReleaseSharedMemory(TEEC_SharedMemory *memory);
TEEC_Result TEEC_OpenSession(TEEC_Context *context, TEEC_Session *session, const TEEC_UUID *destination,
			     uint32_t connectionMethod, const void *connectionData, TEEC_Operation *operation,
			     uint32_t *returnOrigin);
void TEEC_CloseSession(TEEC_Session *session);
TEEC_Result TEEC_InvokeCommand(TEEC_Session *session, uint32_t commandID, TEEC_Operation *operation,
			       uint32_t *returnOrigin);

#endif
