/* Checker calibration only. Never linked into QUM. */
.text
.globl leaky
.type leaky,@function
leaky:
    test $1, %edi
    jz .Lzero
    ret
.Lzero:
    ret
.size leaky, .-leaky
.section .note.GNU-stack,"",@progbits
