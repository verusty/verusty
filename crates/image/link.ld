/* Verusty runs where TF-A loads it. The address is fixed, so nothing is relocated at run time. */

ENTRY(_start)

MEMORY
{
    /* Secure DRAM of QEMU virt, as TF-A gives it to BL32. scripts/mkimage.py checks the same range,
       and src/memory.rs maps by the symbols below. */
    SECURE (rwx) : ORIGIN = 0x0e100000, LENGTH = 0x00f00000
}

/* Each part starts on a page of its own, since each is mapped with other rights. */
SECTIONS
{
    /* TF-A enters at the first byte. Read and execute. */
    .text : {
        __text_start = .;
        KEEP(*(.text.boot))
        *(.text .text.*)
    } > SECURE

    /* Read only. */
    .rodata : ALIGN(4096) {
        __rodata_start = .;
        *(.rodata .rodata.*)
    } > SECURE

    /* The packed programs for S-EL0. The kernel reads them, and shows their pages to S-EL0. So nothing else may lie in
       these pages. */
    .programs : ALIGN(4096) {
        __programs_start = .;
        KEEP(*(.programs))
        . = ALIGN(4096);
        __programs_end = .;
    } > SECURE

    /* From here on read and write. */
    .data : ALIGN(4096) {
        __data_start = .;
        *(.data .data.*)
    } > SECURE

    /* Not in the file: the entry code clears it, 16 bytes at a time. */
    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        KEEP(*(.bss.sample))
        *(.bss .bss.* COMMON)
        . = ALIGN(16);
        __bss_end = .;
    } > SECURE

    /* Memory for programs at S-EL0. Not cleared here: the kernel does it before it gives a page away. */
    .pool (NOLOAD) : ALIGN(4096) {
        KEEP(*(.pool))
        . = ALIGN(4096);
    } > SECURE

    /* Not cleared: nothing reads a stack before writing it. Each stack has a guard page below it. */
    .stacks (NOLOAD) : ALIGN(4096) {
        __stacks_start = .;
        KEEP(*(.stacks))
        . = ALIGN(4096);
        __stacks_end = .;
    } > SECURE

    /DISCARD/ : {
        *(.eh_frame .eh_frame_hdr .note .note.*)
    }
}

ASSERT(_start == ORIGIN(SECURE), "the entry must be the first instruction")
