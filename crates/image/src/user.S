// To S-EL0 and back, and the registers that Linux may have in use then. docs/BOOT.md, "S-EL0", has the reasons.

.arch_extension fp
.arch_extension simd
.arch_extension sve

.equ FPEN, 3 << 20                      // CPACR_EL1: no trap for floating point
.equ ZEN, 3 << 16                       // nor for SVE

.macro each_pair_of_v op, base
    \op     q0, q1, [\base]
    \op     q2, q3, [\base, #32]
    \op     q4, q5, [\base, #64]
    \op     q6, q7, [\base, #96]
    \op     q8, q9, [\base, #128]
    \op     q10, q11, [\base, #160]
    \op     q12, q13, [\base, #192]
    \op     q14, q15, [\base, #224]
    \op     q16, q17, [\base, #256]
    \op     q18, q19, [\base, #288]
    \op     q20, q21, [\base, #320]
    \op     q22, q23, [\base, #352]
    \op     q24, q25, [\base, #384]
    \op     q26, q27, [\base, #416]
    \op     q28, q29, [\base, #448]
    \op     q30, q31, [\base, #480]
.endm

.section .text.user, "ax"

// x0: the frame, in the order of `Frame` in crates/space/src/user.rs. x1: TTBR0_EL1 for the space.
// Returns when S-EL0 stops, with the kind of the exception: 0 synchronous, 1 IRQ, 2 FIQ, 3 SError. ESR_EL1 and FAR_EL1
// are then as the exception left them. Exceptions stay masked in the kernel, so nothing comes between.
.global run_user
run_user:
    stp     x29, x30, [sp, #-112]!
    stp     x19, x20, [sp, #16]
    stp     x21, x22, [sp, #32]
    stp     x23, x24, [sp, #48]
    stp     x25, x26, [sp, #64]
    stp     x27, x28, [sp, #80]
    str     x0, [sp, #96]               // `user_exit` looks for it there
    // Table entries that some core wrote before it gave up the lock are visible to this one from here on.
    dsb     ishst
    isb
    msr     ttbr0_el1, x1               // the first GB is the same, so this code and the stack stay where they are
    mov     x9, #FPEN                   // SVE goes on trapping
    msr     cpacr_el1, x9
    isb
    add     x9, x0, #{V}
    each_pair_of_v ldp, x9              // this clears the upper parts of Z as well
    ldp     x9, x10, [x0, #{FPCR}]
    msr     fpcr, x9
    msr     fpsr, x10
    ldp     x9, x10, [x0, #{SP}]
    msr     sp_el0, x9
    msr     elr_el1, x10
    ldp     x9, x10, [x0, #{PSTATE}]
    msr     spsr_el1, x9
    msr     tpidr_el0, x10
    ldp     x2, x3, [x0, #16]
    ldp     x4, x5, [x0, #32]
    ldp     x6, x7, [x0, #48]
    ldp     x8, x9, [x0, #64]
    ldp     x10, x11, [x0, #80]
    ldp     x12, x13, [x0, #96]
    ldp     x14, x15, [x0, #112]
    ldp     x16, x17, [x0, #128]
    ldp     x18, x19, [x0, #144]
    ldp     x20, x21, [x0, #160]
    ldp     x22, x23, [x0, #176]
    ldp     x24, x25, [x0, #192]
    ldp     x26, x27, [x0, #208]
    ldp     x28, x29, [x0, #224]
    ldr     x30, [x0, #240]
    ldp     x0, x1, [x0]
    eret
    dsb     nsh                         // no speculation past the end
    isb

// From the vectors in entry.S, with the kind of the exception in x1. sp is where `run_user` left it, less 16 bytes with the
// x0 and x1 of S-EL0, since the kernel has not run since.
.global user_exit
user_exit:
    ldr     x0, [sp, #112]
    stp     x2, x3, [x0, #16]
    stp     x4, x5, [x0, #32]
    stp     x6, x7, [x0, #48]
    stp     x8, x9, [x0, #64]
    stp     x10, x11, [x0, #80]
    stp     x12, x13, [x0, #96]
    stp     x14, x15, [x0, #112]
    stp     x16, x17, [x0, #128]
    stp     x18, x19, [x0, #144]
    stp     x20, x21, [x0, #160]
    stp     x22, x23, [x0, #176]
    stp     x24, x25, [x0, #192]
    stp     x26, x27, [x0, #208]
    stp     x28, x29, [x0, #224]
    str     x30, [x0, #240]
    ldp     x2, x3, [sp], #16
    stp     x2, x3, [x0]
    mrs     x9, sp_el0
    mrs     x10, elr_el1
    stp     x9, x10, [x0, #{SP}]
    mrs     x9, spsr_el1
    mrs     x10, tpidr_el0
    stp     x9, x10, [x0, #{PSTATE}]
    mrs     x9, fpcr
    mrs     x10, fpsr
    stp     x9, x10, [x0, #{FPCR}]
    add     x9, x0, #{V}
    each_pair_of_v stp, x9
    adrp    x9, {tables}
    msr     ttbr0_el1, x9
    msr     cpacr_el1, xzr
    isb
    mrs     x9, id_aa64mmfr1_el1        // as `ban_user_memory` in entry.S
    ubfx    x9, x9, #20, #4
    cbz     x9, 1f
    .inst   0xd500419f                  // msr pan, #1
1:  mov     x0, x1
    ldp     x19, x20, [sp, #16]
    ldp     x21, x22, [sp, #32]
    ldp     x23, x24, [sp, #48]
    ldp     x25, x26, [sp, #64]
    ldp     x27, x28, [sp, #80]
    ldp     x29, x30, [sp], #112
    ret

.macro each_z op, base
    .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    \op     z\n, [\base, #\n, mul vl]
    .endr
.endm

.macro each_p op, base
    .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    \op     p\n, [\base, #\n, mul vl]
    .endr
.endm

// ZCR_EL1 to the longest vectors that TF-A allows. The architecture takes a length that is too long for the longest.
.macro longest_vectors tmp
    mov     \tmp, #0x1ff
    msr     s3_0_c1_c2_0, \tmp
    isb
.endm

// On each core when it starts. TF-A must have been built with ENABLE_SVE_FOR_SWD=1, or this ends there.
.global start_sve
start_sve:
    mov     x9, #(FPEN | ZEN)
    msr     cpacr_el1, x9
    isb
    longest_vectors x9
    rdvl    x0, #1
    msr     cpacr_el1, xzr
    isb
    ret

// x0: `Vectors` in user.rs. Z, P and FFR for a chip with SVE. FFR goes through P0, so it is the last one saved and the
// first one loaded.
.global save_sve
save_sve:
    mov     x9, #(FPEN | ZEN)
    msr     cpacr_el1, x9
    isb
    mrs     x9, s3_0_c1_c2_0            // ZCR_EL1 as Linux has it
    mrs     x10, fpcr
    stp     x9, x10, [x0]
    mrs     x9, fpsr
    str     x9, [x0, #16]
    longest_vectors x9
    add     x10, x0, #{Z}
    each_z  str, x10
    add     x10, x0, #{P} & 0xfff
    add     x10, x10, #{P} & 0xfff000
    each_p  str, x10
    rdffr   p0.b
    str     p0, [x10, #16, mul vl]
    msr     cpacr_el1, xzr
    isb
    ret

.global load_sve
load_sve:
    mov     x9, #(FPEN | ZEN)
    msr     cpacr_el1, x9
    isb
    longest_vectors x9
    add     x10, x0, #{Z}
    each_z  ldr, x10
    add     x10, x0, #{P} & 0xfff
    add     x10, x10, #{P} & 0xfff000
    ldr     p0, [x10, #16, mul vl]
    wrffr   p0.b
    each_p  ldr, x10
    ldr     x9, [x0, #16]
    msr     fpsr, x9
    ldp     x9, x10, [x0]
    msr     fpcr, x10
    msr     s3_0_c1_c2_0, x9
    msr     cpacr_el1, xzr
    isb
    ret

// The same for a chip without SVE.
.global save_simd
save_simd:
    mov     x9, #FPEN
    msr     cpacr_el1, x9
    isb
    mrs     x9, fpcr
    mrs     x10, fpsr
    stp     x9, x10, [x0, #8]
    add     x10, x0, #{Z}
    each_pair_of_v stp, x10
    msr     cpacr_el1, xzr
    isb
    ret

.global load_simd
load_simd:
    mov     x9, #FPEN
    msr     cpacr_el1, x9
    isb
    add     x10, x0, #{Z}
    each_pair_of_v ldp, x10
    ldp     x9, x10, [x0, #8]
    msr     fpcr, x9
    msr     fpsr, x10
    msr     cpacr_el1, xzr
    isb
    ret

// Copies between a page of the kernel and an address of S-EL0. x0: TTBR0_EL1 for the space, x1: from, x2: to, x3: how many
// bytes, at least 1. The side of S-EL0 is accessed with its rights, so a mistake of the kernel ends in an exception.
// Whole words if both sides are aligned for it, else bytes.
.macro copy load, store, load_byte, store_byte
    dsb     ishst                       // as in `run_user`
    isb
    msr     ttbr0_el1, x0
    isb
    orr     x9, x1, x2
    tst     x9, #7
    b.ne    2f
1:  subs    x3, x3, #8
    b.lo    3f
    \load   x9, [x1]
    \store  x9, [x2]
    add     x1, x1, #8
    add     x2, x2, #8
    b       1b
3:  add     x3, x3, #8
    cbz     x3, 4f
2:  \load_byte w9, [x1]
    \store_byte w9, [x2]
    add     x1, x1, #1
    add     x2, x2, #1
    subs    x3, x3, #1
    b.ne    2b
4:  adrp    x9, {tables}
    msr     ttbr0_el1, x9
    isb
    ret
.endm

.global copy_from_user
copy_from_user:
    copy    ldtr, str, ldtrb, strb

.global copy_to_user
copy_to_user:
    copy    ldr, sttr, ldrb, sttrb
