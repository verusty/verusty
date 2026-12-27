/* TF-A loads bl33.bin to NS_IMAGE_OFFSET and jumps to its first byte. The sections are in image.ld of aarch64-rt. */
MEMORY
{
    image : ORIGIN = 0x60000000, LENGTH = 2M
}

ASSERT(entry == ORIGIN(image), "the entry must be the first instruction")
