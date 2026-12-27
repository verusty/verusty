// Entry from TF-A, the vector table for its dispatcher (opteed), and the exception vectors.
// docs/BOOT.md describes the contract.

// Sets sp to the top of this core's own stack. Keeps x0-x8, changes x9-x11 and the flags.
// The index is computed as TF-A does on this platform: 16 cores in a cluster. A core outside the
// range has no stack, so it stops here, without a message.
.macro set_stack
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
    mov     x9, #{STACK_SIZE}
    madd    x11, x10, x9, x11
    mov     sp, x11
.endm

// Puts EL1 into a known state on a core that TF-A has just given us. Changes x9.
.macro init_el1
    msr     daifset, #0xf
    ldr     x9, ={SCTLR}
    msr     sctlr_el1, x9
    // Any floating-point or SVE instruction traps: those registers hold values of the normal world.
    msr     cpacr_el1, xzr
    adrp    x9, exception_vectors
    add     x9, x9, :lo12:exception_vectors
    msr     vbar_el1, x9
    msr     tpidr_el1, xzr              // no failure reported yet, see `stop_reporting`
    isb
.endm

// Leaves for TF-A with x1 as set by the caller. x2-x4 are cleared, since TF-A passes x1-x4 on to
// the normal world after a call. It never comes back here: each entry goes through the table.
.macro return_to_monitor function
    mov     x2, xzr
    mov     x3, xzr
    mov     x4, xzr
    movz    x0, #0xbe00, lsl #16        // fast call, owner 62: the dispatcher
    movk    x0, #\function
    smc     #0
    b       stop
.endm

.section .text.boot, "ax"

.global _start
_start:
    init_el1
    set_stack
    adrp    x9, __bss_start
    add     x9, x9, :lo12:__bss_start
    adrp    x10, __bss_end
    add     x10, x10, :lo12:__bss_end
1:  cmp     x9, x10
    b.hs    2f
    stp     xzr, xzr, [x9], #16
    b       1b
2:  bl      {boot}
    adrp    x1, vector_table
    add     x1, x1, :lo12:vector_table
    return_to_monitor 0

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

// x0-x7 hold the arguments of the caller in the normal world.
enter_yielding_smc:
    set_stack
    bl      {yielding_smc}
    mov     w1, w0                      // also clears the upper half
    return_to_monitor 5

enter_fast_smc:
    set_stack
    bl      {fast_smc}
    mov     w1, w0
    return_to_monitor 5

// A new core, with nothing but the state that TF-A gives a fresh context. x1 = 0 means success
// here and below. TF-A panics on anything else.
enter_cpu_on:
    init_el1
    set_stack
    bl      {cpu_on}
    mov     x1, xzr
    return_to_monitor 1

enter_cpu_off:
    set_stack
    bl      {cpu_off}
    mov     x1, xzr
    return_to_monitor 2

// TF-A has restored the system registers of EL1 that it saved after the suspend.
enter_cpu_resume:
    mov     x1, xzr
    return_to_monitor 4

// Nothing to save: no state lives in this core between two entries.
enter_cpu_suspend:
    mov     x1, xzr
    return_to_monitor 3

enter_fiq:
    set_stack
    bl      {fiq}
    mov     x1, xzr
    return_to_monitor 6

enter_system_off:
    set_stack
    bl      {system_off}
    mov     x1, xzr
    return_to_monitor 7

enter_system_reset:
    set_stack
    bl      {system_reset}
    mov     x1, xzr
    return_to_monitor 8

// Stops this core for good, with every exception masked.
.global stop
stop:
    msr     daifset, #0xf
1:  wfe
    b       1b

// Every exception is an error at this stage: report it and stop.
.macro vector index
    .balign 0x80
    mov     x0, #\index
    b       exception
.endm

.balign 0x800
exception_vectors:
    vector  0
    vector  1
    vector  2
    vector  3
    vector  4
    vector  5
    vector  6
    vector  7
    vector  8
    vector  9
    vector  10
    vector  11
    vector  12
    vector  13
    vector  14
    vector  15

// Starts at the top of the stack again, because sp itself may be what is wrong. A second
// exception, from the report, must not report again.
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
.balign 16
    .space  {CORES} * {STACK_SIZE}
