/* The address space of a program at S-EL0. `Program::own_at` in crates/space says the same, and scripts/pack.py refuses
   anything else. From the start: a page left out, code, constants, data, zeroed memory, a page left out, stack. */

ENTRY(_start)

STACK_SIZE = 32K;

PHDRS
{
    code PT_LOAD FLAGS(5);
    constants PT_LOAD FLAGS(4);
    data PT_LOAD FLAGS(6);
    stack PT_LOAD FLAGS(6);
}

SECTIONS
{
    . = 0x40001000;

    .text : {
        *(.text.start)
        *(.text .text.*)
        . = ALIGN(4096);
    } :code

    .rodata : ALIGN(4096) {
        *(.rodata .rodata.*)
        . = ALIGN(4096);
    } :constants

    .data : ALIGN(4096) {
        *(.data .data.*)
        *(.got .got.*)
        . = ALIGN(4096);
    } :data

    /* Zeroed by the kernel. In a service the first two pages are for its input and output. */
    .bss (NOLOAD) : ALIGN(4096) {
        KEEP(*(.bss.pages))
        *(.bss .bss.* COMMON)
        . = ALIGN(4096);
    } :data

    . += 4096;

    .stack (NOLOAD) : ALIGN(4096) {
        . += STACK_SIZE;
        __stack_end = .;
    } :stack

    /DISCARD/ : {
        *(.eh_frame .eh_frame_hdr .note .note.* .comment)
    }
}
