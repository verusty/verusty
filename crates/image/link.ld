/* Verusty runs where TF-A loads it. The address is fixed, so nothing is relocated at run time. */

ENTRY(_start)

MEMORY
{
    /* Secure DRAM of QEMU virt, as TF-A gives it to BL32. scripts/mkimage.py checks the same range. */
    SECURE (rwx) : ORIGIN = 0x0e100000, LENGTH = 0x00f00000
}

SECTIONS
{
    /* TF-A enters at the first byte. */
    .text : {
        KEEP(*(.text.boot))
        *(.text .text.*)
    } > SECURE

    /* Page boundaries, for the page tables to come. */
    .rodata : ALIGN(4096) {
        *(.rodata .rodata.*)
    } > SECURE

    .data : ALIGN(4096) {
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

    /* Not cleared: nothing reads a stack before writing it. */
    .stacks (NOLOAD) : ALIGN(4096) {
        __stacks_start = .;
        KEEP(*(.stacks))
        __stacks_end = .;
    } > SECURE

    /DISCARD/ : {
        *(.eh_frame .eh_frame_hdr .note .note.*)
    }
}

ASSERT(_start == ORIGIN(SECURE), "the entry must be the first instruction")
