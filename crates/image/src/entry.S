// Entry from TF-A, the ways in and out for its two dispatchers (a vector table for opteed, a loop for spmd), and the
// exception vectors.
// docs/BOOT.md describes the contract.

// From here on an ordinary access of the kernel to memory of S-EL0 faults. Only `ldtr` and `sttr` still work. Before Armv8.1
// the processor cannot do this. After each exception it is off again, so user.S has the same. Changes x9.
.macro ban_user_memory
    mrs     x9, id_aa64mmfr1_el1
    ubfx    x9, x9, #20, #4             // PAN
    cbz     x9, 9f
    .inst   0xd500419f                  // msr pan, #1
9:
.endm

// Sets sp to the top of this core's own stack. Keeps x0-x8, changes x9-x11 and the flags.
// The index is computed as TF-A does on this platform: 16 cores in a cluster. `core_number` in arch.rs
// does the same. A core outside the range has no stack, so it stops here, without a message.
// TF-A enters with all exceptions masked. The locks rely on that, so this makes sure.
.macro set_stack
    msr     daifset, #0xf
    mrs     x9, mpidr_el1
    ubfx    x10, x9, #16, #8            // Aff2
    cbnz    x10, stop
    ubfx    x10, x9, #32, #8            // Aff3
    cbnz    x10, stop
    ubfx    x10, x9, #0, #8             // Aff0
    cmp     x10, #16
    b.hs    stop
    ubfx    x11, x9, #8, #8             // Aff1
    add     x10, x10, x11, lsl #4
    cmp     x10, #{CORES}
    b.hs    stop
    adrp    x11, __stacks_start
    add     x11, x11, :lo12:__stacks_start
    add     x10, x10, #1
    ldr     x9, ={STACK_STRIDE}
    madd    x11, x10, x9, x11
    mov     sp, x11
    ban_user_memory
.endm

// Puts EL1 into a known state on a core that TF-A has just given us, with the MMU and the caches off.
// Changes x9.
.macro init_el1
    msr     daifset, #0xf
    ldr     x9, ={SCTLR_OFF}
    msr     sctlr_el1, x9
    // Any floating-point or SVE instruction traps: those registers hold values of the normal world.
    msr     cpacr_el1, xzr
    adrp    x9, exception_vectors
    add     x9, x9, :lo12:exception_vectors
    msr     vbar_el1, x9
    msr     tpidr_el1, xzr              // no failure reported yet, see `start_reporting`
    // S-EL0 can read both. TF-A keeps them apart from those of the normal world.
    msr     tpidrro_el0, xzr
    mov     x9, #1                      // EL0PCTEN: it may read the physical counter, and no other timer register
    msr     cntkctl_el1, x9
    mov     x9, #0x1000                 // TDCC: nor the channel to a debugger, which both worlds share
    msr     mdscr_el1, x9
    isb
.endm

// Removes the lines of our memory from the caches, from the first byte of the image to the last stack.
// Only while the MMU is off, and before any other core runs. Changes x9-x12 and the flags.
.macro drop_lines operation
    mrs     x9, ctr_el0
    ubfx    x9, x9, #16, #4             // DminLine: the smallest line, as a power of two, in words
    mov     x10, #4
    lsl     x10, x10, x9
    adrp    x11, __text_start
    adrp    x12, __stacks_end           // both are page boundaries
    dsb     sy                          // what we wrote past the caches is in memory first
1:  dc      \operation, x11
    add     x11, x11, x10
    cmp     x11, x12
    b.lo    1b
    dsb     sy
.endm

// Leaves for TF-A with x1 to x4 as set by the caller. After a call TF-A passes them on to the normal
// world. It never comes back here: each entry goes through the table.
.macro leave function
    movz    x0, #0xbe00, lsl #16        // fast call, owner 62: the dispatcher
    movk    x0, #\function
    smc     #0
    b       stop
.endm

// The same where there is no answer. x1 = 0 means success, and TF-A panics on anything else.
.macro return_to_monitor function
    mov     x1, xzr
    mov     x2, xzr
    mov     x3, xzr
    mov     x4, xzr
    leave   \function
.endm

.section .text.boot, "ax"

.global _start
_start:
    init_el1
    // TF-A had this memory in its caches. A line that is written back later would destroy what we write
    // now, past the caches. Cleaning too, and not only invalidating, keeps the image if TF-A has not
    // written all of it back.
    drop_lines civac
    set_stack
    adrp    x9, __bss_start
    add     x9, x9, :lo12:__bss_start
    adrp    x10, __bss_end
    add     x10, x10, :lo12:__bss_end
1:  cmp     x9, x10
    b.hs    2f
    stp     xzr, xzr, [x9], #16
    b       1b
2:  // Ones in the whole stack, so that `boot` can check how much of it was used.
    mov     x9, sp
    sub     x10, x9, #{STACK_SIZE}
    mov     x11, #-1
3:  stp     x11, x11, [x10], #16
    cmp     x10, x9
    b.lo    3b
    mov     x0, x2                      // the address of the device tree
    bl      {boot}
    cbnz    x0, ffa_ready
    adrp    x1, vector_table
    add     x1, x1, :lo12:vector_table
    mov     x2, xzr
    mov     x3, xzr
    mov     x4, xzr
    leave   0

// Called by `boot` once the page tables are written. Until now all writes went past the caches, so the
// caches must hold nothing of our memory when they go on, not even clean lines. Invalidating is enough.
.global first_mmu_on
first_mmu_on:
    drop_lines ivac
    // and on to:

// Switches on the MMU and the caches of this core, with the tables that every core uses. The upper half of
// the address space stays off, until `use_window` in arch.rs. Reads only constants of the image: what
// another core wrote may still lie in its cache. Keeps x0-x8, changes x9-x11 and the flags.
mmu_on:
    ldr     x9, ={MAIR}
    msr     mair_el1, x9
    ldr     x9, ={TCR}
    mrs     x10, id_aa64mmfr0_el1
    and     x10, x10, #0xf              // PARange: the size of a physical address
    mov     x11, #5                     // 48 bits, the most that pages of 4 KB can hold here
    cmp     x10, x11
    csel    x10, x10, x11, lo
    bfi     x9, x10, #{IPS_SHIFT}, #3
    msr     tcr_el1, x9
    adrp    x9, {tables}                // the root is the first table, on a page boundary
    msr     ttbr0_el1, x9
    dsb     sy                          // the tables are written
    isb
    tlbi    vmalle1                     // what the TLB holds after a reset is not defined
    ic      iallu
    dsb     nsh
    isb
    ldr     x9, ={SCTLR_ON}
    msr     sctlr_el1, x9
    isb
    ret

// The dispatcher sets the program counter to an entry of this table, so each entry is one
// instruction of 4 bytes. The order is fixed by struct optee_vectors in TF-A.
.balign 8
vector_table:
    b       enter_yielding_smc
    b       enter_fast_smc
    b       enter_cpu_on
    b       enter_cpu_off
    b       enter_cpu_resume
    b       enter_cpu_suspend
    b       enter_fiq
    b       enter_system_off
    b       enter_system_reset

// x0-x7 hold the arguments of the caller in the normal world. A call returns its four words in x0 and x1.
// They go into the low halves of x1 to x4. This also clears the upper halves.
.macro return_answer
    lsr     x4, x1, #32
    mov     w3, w1
    lsr     x2, x0, #32
    mov     w1, w0
    leave   5
.endm

enter_yielding_smc:
    set_stack
    bl      {yielding_smc}
    return_answer

enter_fast_smc:
    set_stack
    bl      {fast_smc}
    return_answer

// A new core, with nothing but the state that TF-A gives a fresh context.
enter_cpu_on:
    init_el1
    bl      mmu_on                      // before the first access to memory
    set_stack
    bl      {cpu_on}
    return_to_monitor 1

enter_cpu_off:
    set_stack
    bl      {cpu_off}
    return_to_monitor 2

// After a suspend with power down. TF-A has restored the registers of EL1 that it saved after `enter_cpu_suspend`, so the
// MMU is off. The rest is as on a new core: what its TLB and instruction cache hold is not defined.
enter_cpu_resume:
    init_el1
    bl      mmu_on
    set_stack
    bl      {cpu_resume}
    return_to_monitor 4

// No state lives in this core between two entries, so there is nothing to save. But TF-A saves our registers now, and
// restores them before we run again. With the MMU on, our first instruction would then be fetched through a TLB that
// nobody has cleared. The code is mapped to its own address, and is in memory, so it goes on without MMU and caches.
enter_cpu_suspend:
    ldr     x9, ={SCTLR_OFF}
    msr     sctlr_el1, x9
    isb
    return_to_monitor 3

enter_fiq:
    set_stack
    bl      {fiq}
    return_to_monitor 6

enter_system_off:
    set_stack
    bl      {system_off}
    return_to_monitor 7

enter_system_reset:
    set_stack
    bl      {system_reset}
    return_to_monitor 8

// From here on for spmd. It has no table: each message comes behind our own `smc`, in x0 to x7, and the next `smc` takes the
// answer along.

// A new core, as in `enter_cpu_on`.
.global ffa_secondary
ffa_secondary:
    init_el1
    bl      mmu_on
    set_stack
    bl      {cpu_on}
// The start of this core is over. FFA_MSG_WAIT, and all else 0.
ffa_ready:
    ldr     w0, ={MSG_WAIT}
    mov     x1, xzr
    mov     x2, xzr
    mov     x3, xzr
    mov     x4, xzr
    mov     x5, xzr
    mov     x6, xzr
    mov     x7, xzr
ffa_loop:
    // Under some versions TF-A passes these on to Linux, and they hold what the compiler left there.
    mov     x8, xzr
    mov     x9, xzr
    mov     x10, xzr
    mov     x11, xzr
    mov     x12, xzr
    mov     x13, xzr
    mov     x14, xzr
    mov     x15, xzr
    mov     x16, xzr
    mov     x17, xzr
    smc     #0
    // Nothing is kept on the stack from one message to the next, nor in any other register.
    set_stack
    sub     sp, sp, #64
    stp     x0, x1, [sp]
    stp     x2, x3, [sp, #16]
    stp     x4, x5, [sp, #32]
    stp     x6, x7, [sp, #48]
    mov     x0, sp
    bl      {ffa_call}
    ldp     x0, x1, [sp]
    ldp     x2, x3, [sp, #16]
    ldp     x4, x5, [sp, #32]
    ldp     x6, x7, [sp, #48]
    b       ffa_loop

// Stops this core for good, with every exception masked.
.global stop
stop:
    msr     daifset, #0xf
1:  wfe
    b       1b

// An exception of the kernel itself is an error: report it and stop.
.macro vector index
    .balign 0x80
    mov     x0, #\index
    b       exception
.endm

// S-EL0 stopped: back to whoever called `run_user`, see user.S.
.macro user_vector kind
    .balign 0x80
    stp     x0, x1, [sp, #-16]!
    mov     x1, #\kind
    b       user_exit
.endm

.balign 0x800
.global exception_vectors
exception_vectors:
    vector  0
    vector  1
    vector  2
    vector  3
    vector  4
    vector  5
    vector  6
    vector  7
    user_vector 0
    user_vector 1
    user_vector 2
    user_vector 3
    vector  12
    vector  13
    vector  14
    vector  15

// Starts at the top of the stack again, because sp itself may be what is wrong: after an overflow it
// points into the guard page. A second exception, from the report, must not report again.
exception:
    mrs     x9, tpidr_el1
    cbnz    x9, stop
    mov     x9, #1
    msr     tpidr_el1, x9
    set_stack
    mrs     x1, esr_el1
    mrs     x2, elr_el1
    mrs     x3, far_el1
    mrs     x4, spsr_el1
    bl      {exception}
    b       stop

// Keeps .bss from being empty, so that every boot runs the loop above and `boot` can check it.
.section .bss.sample, "aw", %nobits
    .space  40

.section .stacks, "aw", %nobits
.balign 4096
    .space  {CORES} * {STACK_STRIDE}
