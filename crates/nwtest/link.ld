/* TF-A loads bl33.bin to NS_IMAGE_OFFSET and jumps to its first byte. */
ENTRY(_start)

SECTIONS
{
    . = 0x60000000;
    .text : { KEEP(*(.text.boot)) *(.text .text.*) }
    .rodata : { *(.rodata .rodata.*) }
    .data : { *(.data .data.*) }
    /* Not in the file, so the entry code clears it. */
    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        *(.bss .bss.*) *(COMMON)
        . = ALIGN(16);
        __bss_end = .;
        . += 0x10000;
        __stack_top = .;
        . += 0x4000;
        __exception_stack_top = .;
    }
    /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
