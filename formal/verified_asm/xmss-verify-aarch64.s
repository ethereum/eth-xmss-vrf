	.file	"xmss_verify_asm.e32738de52cb6f45-cgu.0"
	.section	.text.memcmp,"ax",@progbits
	.globl	memcmp
	.p2align	2
	.type	memcmp,@function
memcmp:
.Lfunc_begin0:
	.cfi_startproc
	cbz	x2, .LBB0_3
.LBB0_1:
	ldrb	w8, [x0], #1
	ldrb	w9, [x1], #1
	subs	w8, w8, w9
	b.ne	.LBB0_4
	//APP
	//NO_APP
	subs	x2, x2, #1
	b.ne	.LBB0_1
.LBB0_3:
	mov	w8, wzr
.LBB0_4:
	mov	w0, w8
	ret
.Lfunc_end0:
	.size	memcmp, .Lfunc_end0-memcmp
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	2
	.type	memcpy,@function
memcpy:
.Lfunc_begin1:
	.cfi_startproc
	cbz	x2, .LBB1_3
	mov	x8, x0
.LBB1_2:
	ldrb	w9, [x1], #1
	strb	w9, [x8], #1
	//APP
	//NO_APP
	subs	x2, x2, #1
	b.ne	.LBB1_2
.LBB1_3:
	ret
.Lfunc_end1:
	.size	memcpy, .Lfunc_end1-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	2
	.type	memset,@function
memset:
.Lfunc_begin2:
	.cfi_startproc
	cbz	x2, .LBB2_3
	mov	x8, x0
.LBB2_2:
	strb	w1, [x8], #1
	//APP
	//NO_APP
	subs	x2, x2, #1
	b.ne	.LBB2_2
.LBB2_3:
	ret
.Lfunc_end2:
	.size	memset, .Lfunc_end2-memset
	.cfi_endproc

	.section	.text.xmss_verify,"ax",@progbits
	.globl	xmss_verify
	.p2align	2
	.type	xmss_verify,@function
xmss_verify:
.Lfunc_begin3:
	.cfi_startproc
	cbz	x1, .LBB3_10
	cbz	x0, .LBB3_11
	cmp	x1, #40
	b.ne	.LBB3_10
	cbz	x3, .LBB3_12
	cbz	x2, .LBB3_13
	cmp	x3, #40
	b.ne	.LBB3_12
	cbz	x5, .LBB3_14
	cbz	x4, .LBB3_15
	cmp	x5, #2264
	b.ne	.LBB3_14
	sub	sp, sp, #48
	.cfi_def_cfa_offset 48
	str	x30, [sp, #32]
	.cfi_offset w30, -16
	mov	x1, x0
	add	x0, sp, #8
	mov	x3, x4
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes
	ldrb	w8, [sp, #8]
	ldr	x30, [sp, #32]
	cmp	w8, #255
	cset	w0, ne
	add	sp, sp, #48
	.cfi_def_cfa_offset 0
	.cfi_restore w30
	ret
.LBB3_10:
	mov	w0, #3
	ret
.LBB3_11:
	mov	w0, #2
	ret
.LBB3_12:
	mov	w0, #5
	ret
.LBB3_13:
	mov	w0, #4
	ret
.LBB3_14:
	mov	w0, #7
	ret
.LBB3_15:
	mov	w0, #6
	ret
.Lfunc_end3:
	.size	xmss_verify, .Lfunc_end3-xmss_verify
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,"ax",@progbits
	.p2align	2
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update:
.Lfunc_begin4:
	.cfi_startproc
	ldr	x8, [x0, #336]
	cmp	x8, #135
	b.hi	.LBB4_10
	stp	x30, x25, [sp, #-64]!
	.cfi_def_cfa_offset 64
	stp	x24, x23, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	mov	x19, x2
	mov	x20, x0
	mov	x21, x1
	mov	x9, xzr
	add	x23, x0, #200
	mov	w24, #136
	b	.LBB4_3
.LBB4_2:
	cmp	x25, x19
	mov	x9, x25
	b.hs	.LBB4_9
.LBB4_3:
	sub	x10, x24, x8
	sub	x11, x19, x9
	cmp	x10, x11
	csel	x22, x10, x11, lo
	adds	x25, x22, x9
	cset	w10, hs
	cmp	x25, x19
	csinc	w10, w10, wzr, ls
	tbz	w10, #0, .LBB4_5
	add	x8, x22, x8
	cmp	x8, #136
	str	x8, [x20, #336]
	b.lo	.LBB4_2
	b	.LBB4_6
.LBB4_5:
	add	x0, x23, x8
	add	x1, x21, x9
	mov	x2, x22
	bl	memcpy
	ldr	x8, [x20, #336]
	add	x8, x8, x22
	cmp	x8, #136
	str	x8, [x20, #336]
	b.lo	.LBB4_2
.LBB4_6:
	mov	x8, xzr
.LBB4_7:
	add	x9, x20, x8
	add	x8, x8, #8
	ldr	x10, [x9, #200]
	ldr	x11, [x9]
	cmp	x8, #136
	eor	x10, x10, x11
	str	x10, [x9]
	b.ne	.LBB4_7
	mov	x0, x20
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	mov	x8, xzr
	str	xzr, [x20, #336]
	b	.LBB4_2
.LBB4_9:
	ldp	x20, x19, [sp, #48]
	ldp	x22, x21, [sp, #32]
	ldp	x24, x23, [sp, #16]
	ldp	x30, x25, [sp], #64
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
.LBB4_10:
	ret
.Lfunc_end4:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update, .Lfunc_end4-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,"ax",@progbits
	.p2align	2
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f:
.Lfunc_begin5:
	.cfi_startproc
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	stp	x29, x30, [sp, #96]
	stp	x28, x27, [sp, #112]
	stp	x26, x25, [sp, #128]
	stp	x24, x23, [sp, #144]
	stp	x22, x21, [sp, #160]
	stp	x20, x19, [sp, #176]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w27, -72
	.cfi_offset w28, -80
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	ldp	x9, x6, [x0, #112]
	mov	x8, xzr
	ldp	x10, x28, [x0, #96]
	ldr	x11, [x0, #192]
	ldp	x26, x2, [x0, #80]
	ldr	x4, [x0, #32]
	str	x9, [sp, #88]
	ldp	x14, x9, [x0, #56]
	str	x0, [sp]
	ldp	x21, x7, [x0, #160]
	ldp	x20, x5, [x0, #128]
	stp	x10, x9, [sp, #72]
	ldr	x10, [x0, #72]
	ldp	x23, x12, [x0, #176]
	ldp	x18, x19, [x0, #144]
	ldp	x27, x30, [x0]
	ldp	x29, x17, [x0, #40]
	ldp	x9, x3, [x0, #16]
	stp	x10, x9, [sp, #56]
.LBB5_1:
	mov	x25, x28
	mov	x16, x29
	eor	x28, x29, x27
	eor	x29, x26, x6
	mov	x15, x6
	mov	x6, x30
	eor	x30, x17, x30
	eor	x9, x2, x20
	ldr	x10, [sp, #88]
	mov	x24, x18
	ldp	x18, x1, [sp, #72]
	mov	x22, x20
	mov	x20, x17
	eor	x28, x28, x29
	ldp	x13, x17, [sp, #56]
	eor	x9, x30, x9
	eor	x29, x10, x19
	eor	x30, x11, x4
	eor	x10, x18, x5
	eor	x29, x29, x30
	eor	x9, x9, x7
	stp	x12, x11, [sp, #8]
	eor	x0, x23, x17
	eor	x30, x12, x3
	eor	x28, x28, x21
	eor	x10, x10, x0
	eor	x0, x29, x13
	eor	x29, x25, x24
	eor	x11, x0, x9, ror #63
	eor	x12, x10, x14
	eor	x10, x29, x30
	mov	x29, x13
	eor	x30, x10, x1
	eor	x13, x28, x12, ror #63
	eor	x10, x11, x16
	eor	x9, x9, x30, ror #63
	eor	x16, x11, x26
	str	x10, [sp, #24]
	eor	x10, x11, x15
	eor	x6, x13, x6
	str	x10, [sp, #48]
	mov	x10, x8
	eor	x8, x13, x20
	eor	x20, x13, x2
	eor	x26, x13, x22
	eor	x13, x13, x7
	str	x13, [sp, #40]
	eor	x13, x9, x17
	eor	x12, x12, x0, ror #63
	str	x13, [sp, #32]
	eor	x13, x9, x14
	ldr	x14, [sp, #8]
	eor	x17, x9, x18
	eor	x22, x9, x5
	eor	x9, x9, x23
	eor	x0, x12, x3
	eor	x18, x30, x28, ror #63
	eor	x23, x12, x1
	eor	x28, x12, x25
	eor	x1, x12, x24
	eor	x12, x12, x14
	ldr	x14, [sp, #88]
	eor	x27, x11, x27
	eor	x11, x11, x21
	eor	x5, x18, x19
	eor	x2, x18, x4
	eor	x3, x18, x29
	eor	x21, x18, x14
	ldr	x14, [sp, #16]
	ror	x7, x20, #54
	ror	x20, x26, #19
	ror	x24, x2, #37
	ror	x0, x0, #36
	eor	x19, x18, x14
	ror	x18, x13, #58
	ror	x13, x1, #43
	ror	x26, x19, #50
	ror	x19, x12, #8
	ror	x12, x17, #21
	ror	x17, x8, #20
	mov	x8, x10
	ror	x9, x9, #3
	bic	x2, x26, x13
	bic	x14, x13, x12
	ror	x16, x16, #61
	bic	x25, x12, x17
	eor	x10, x2, x12
	bic	x12, x27, x26
	ror	x1, x3, #44
	eor	x3, x12, x13
	bic	x12, x17, x27
	bic	x13, x0, x9
	eor	x4, x12, x26
	bic	x12, x9, x20
	eor	x30, x14, x17
	eor	x13, x13, x20
	eor	x14, x12, x16
	bic	x12, x16, x1
	ror	x11, x11, #46
	str	x13, [sp, #80]
	bic	x13, x20, x16
	ror	x16, x5, #56
	eor	x29, x12, x0
	bic	x12, x1, x0
	ror	x5, x28, #39
	ror	x15, x6, #63
	eor	x9, x12, x9
	eor	x17, x13, x1
	ror	x21, x21, #25
	stp	x9, x10, [sp, #56]
	bic	x9, x11, x16
	bic	x13, x15, x11
	eor	x9, x9, x5
	bic	x12, x16, x5
	ror	x10, x22, #49
	str	x9, [sp, #72]
	bic	x9, x5, x18
	eor	x28, x13, x16
	eor	x26, x9, x15
	eor	x2, x12, x18
	bic	x9, x18, x15
	bic	x12, x24, x19
	ldp	x13, x15, [sp, #24]
	eor	x9, x9, x11
	eor	x18, x12, x10
	ror	x13, x13, #28
	ldp	x11, x12, [sp, #40]
	str	x9, [sp, #88]
	bic	x9, x19, x10
	bic	x10, x10, x7
	ror	x0, x15, #2
	eor	x5, x9, x7
	bic	x9, x7, x13
	eor	x20, x10, x13
	ror	x11, x11, #62
	ror	x12, x12, #23
	eor	x6, x9, x24
	bic	x9, x13, x24
	adrp	x10, .Lanon.6d6c712f80b1f68e733e25162ec49320.3
	add	x10, x10, :lo12:.Lanon.6d6c712f80b1f68e733e25162ec49320.3
	ldr	x10, [x10, x8]
	ror	x13, x23, #9
	eor	x19, x9, x19
	bic	x9, x11, x12
	add	x8, x8, #8
	eor	x23, x9, x21
	bic	x9, x12, x21
	eor	x10, x10, x27
	bic	x22, x21, x13
	eor	x7, x9, x13
	bic	x9, x13, x0
	bic	x13, x0, x11
	eor	x21, x22, x0
	cmp	x8, #192
	eor	x12, x13, x12
	eor	x11, x9, x11
	eor	x27, x25, x10
	b.ne	.LBB5_1
	ldp	x10, x9, [sp, #64]
	ldr	x8, [sp]
	str	x11, [x8, #192]
	stp	x10, x3, [x8, #16]
	ldp	x11, x10, [sp, #80]
	stp	x4, x29, [x8, #32]
	stp	x27, x30, [x8]
	ldp	x29, x30, [sp, #96]
	stp	x9, x28, [x8, #96]
	ldr	x9, [sp, #56]
	stp	x23, x12, [x8, #176]
	ldp	x24, x23, [sp, #144]
	stp	x18, x19, [x8, #144]
	ldp	x28, x27, [sp, #112]
	stp	x26, x2, [x8, #80]
	ldp	x26, x25, [sp, #128]
	stp	x20, x5, [x8, #128]
	ldp	x20, x19, [sp, #176]
	stp	x21, x7, [x8, #160]
	ldp	x22, x21, [sp, #160]
	stp	x10, x6, [x8, #112]
	stp	x17, x14, [x8, #48]
	stp	x11, x9, [x8, #64]
	add	sp, sp, #192
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w27
	.cfi_restore w28
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end5:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f, .Lfunc_end5-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash,"ax",@progbits
	.p2align	2
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash:
.Lfunc_begin6:
	.cfi_startproc
	sub	sp, sp, #384
	.cfi_def_cfa_offset 384
	stp	x29, x30, [sp, #352]
	stp	x20, x19, [sp, #368]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w30, -24
	.cfi_offset w29, -32
	mov	x19, x1
	mov	x20, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #344
	bl	memset
	add	x0, sp, #8
	mov	x1, x19
	mov	w2, #124
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x1, sp, #8
	mov	x0, x20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	ldp	x20, x19, [sp, #368]
	ldp	x29, x30, [sp, #352]
	add	sp, sp, #384
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end6:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash, .Lfunc_end6-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize,"ax",@progbits
	.p2align	2
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize:
.Lfunc_begin7:
	.cfi_startproc
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	ldr	x9, [x1, #336]
	mov	w8, #135
	mov	x19, x1
	mov	x20, x0
	cmp	x9, #135
	csel	x8, x9, x8, lo
	mov	w9, #136
	add	x21, x1, x8
	sub	x2, x9, x8
	mov	w1, wzr
	add	x0, x21, #200
	bl	memset
	ldrb	w9, [x21, #200]
	mov	x8, xzr
	eor	w9, w9, #0x1
	strb	w9, [x21, #200]
	ldrb	w9, [x19, #335]
	eor	w9, w9, #0x80
	strb	w9, [x19, #335]
.LBB7_1:
	add	x9, x19, x8
	add	x8, x8, #8
	ldr	x10, [x9, #200]
	ldr	x11, [x9]
	cmp	x8, #136
	eor	x10, x10, x11
	str	x10, [x9]
	b.ne	.LBB7_1
	mov	x0, x19
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	mov	x0, x20
	mov	x1, x19
	mov	w2, #32
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	b	memcpy
.Lfunc_end7:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize, .Lfunc_end7-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes,"ax",@progbits
	.p2align	2
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes:
.Lfunc_begin8:
	.cfi_startproc
	stp	x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	stp	x28, x27, [sp, #16]
	stp	x26, x25, [sp, #32]
	stp	x24, x23, [sp, #48]
	stp	x22, x21, [sp, #64]
	stp	x20, x19, [sp, #80]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w27, -72
	.cfi_offset w28, -80
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	sub	sp, sp, #2672
	.cfi_def_cfa_offset 2768
	.cfi_remember_state
	mov	x8, x3
	ldr	xzr, [sp]
	str	x0, [sp, #456]
	ldrb	w9, [x8, #12]!
	mov	x11, x8
	ldrb	w12, [x11, #8]!
	ldrb	w13, [x11, #2]
	ldrb	w11, [x11, #3]
	ldrb	w10, [x8, #9]
	ldrb	w16, [x8, #2]
	lsl	w13, w13, #16
	mov	x17, x8
	ldrb	w14, [x8, #1]
	ldrb	w0, [x17, #4]!
	ldrb	w15, [x8, #3]
	orr	w11, w13, w11, lsl #24
	ldrb	w13, [x17, #2]
	orr	w10, w12, w10, lsl #8
	lsl	x16, x16, #16
	ldrb	w18, [x8, #5]
	mov	x12, x8
	orr	x9, x9, x14, lsl #8
	ldrb	w14, [x17, #3]
	lsl	w13, w13, #16
	orr	w10, w11, w10
	orr	x11, x16, x15, lsl #24
	mov	x20, x1
	ldrb	w16, [x12, #-8]!
	ldurb	w1, [x8, #-7]
	orr	w15, w0, w18, lsl #8
	orr	w13, w13, w14, lsl #24
	ldrb	w14, [x12, #3]
	ldrb	w17, [x12, #2]
	ldrb	w18, [x12, #4]!
	ldrb	w0, [x12, #2]
	ldurb	w8, [x8, #-3]
	orr	x9, x11, x9
	orr	w11, w13, w15
	lsl	x13, x17, #16
	orr	x15, x16, x1, lsl #8
	ldrb	w12, [x12, #3]
	lsl	w16, w0, #16
	ldrb	w23, [x3, #2]
	ldrb	w21, [x3, #1]
	orr	x13, x13, x14, lsl #24
	orr	w8, w18, w8, lsl #8
	ldrb	w24, [x3]
	orr	w12, w16, w12, lsl #24
	ldrb	w25, [x3, #3]
	orr	x9, x9, x11, lsl #32
	lsl	w11, w23, #16
	orr	x13, x13, x15
	orr	w8, w12, w8
	orr	w12, w24, w21, lsl #8
	add	x19, sp, #552
	orr	w11, w11, w25, lsl #24
	orr	x8, x13, x8, lsl #32
	mov	x22, x2
	str	x9, [sp, #560]
	add	x0, x19, #20
	mov	x1, x20
	orr	w9, w11, w12
	mov	w2, #20
	str	x3, [sp, #440]
	str	w10, [sp, #568]
	str	w9, [sp, #468]
	str	x8, [sp, #552]
	bl	memcpy
	add	x0, x19, #40
	add	x1, x20, #20
	mov	w2, #20
	bl	memcpy
	adrp	x1, .Lanon.6d6c712f80b1f68e733e25162ec49320.2
	add	x1, x1, :lo12:.Lanon.6d6c712f80b1f68e733e25162ec49320.2
	add	x0, x19, #60
	mov	w2, #20
	bl	memcpy
	add	x0, x19, #80
	mov	x1, x22
	mov	w2, #40
	bl	memcpy
	add	x0, sp, #2296
	add	x1, sp, #552
	mov	w2, #120
	add	x19, sp, #2296
	bl	memcpy
	add	x0, sp, #2640
	add	x1, sp, #2296
	strb	w25, [sp, #2419]
	strb	w23, [sp, #2418]
	strb	w21, [sp, #2417]
	add	x21, sp, #2640
	strb	w24, [sp, #2416]
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash
	mov	x8, xzr
.LBB8_1:
	ldrb	w9, [x21], #1
	add	x11, x19, x8
	add	x8, x8, #4
	lsr	w10, w9, #6
	ubfx	w12, w9, #4, #2
	ubfx	w13, w9, #2, #2
	cmp	x8, #80
	and	w9, w9, #0x3
	strb	w10, [x11]
	strb	w12, [x11, #1]
	strb	w13, [x11, #2]
	strb	w9, [x11, #3]
	b.ne	.LBB8_1
	ldrb	w8, [sp, #2296]
	ldrb	w13, [sp, #2297]
	ldrb	w9, [sp, #2298]
	ldrb	w10, [sp, #2299]
	ldrb	w11, [sp, #2300]
	ldrb	w12, [sp, #2301]
	stp	x13, x8, [sp, #392]
	add	x8, x13, x8
	ldrb	w13, [sp, #2302]
	stp	x10, x9, [sp, #424]
	add	x9, x9, x10
	add	x10, x11, x12
	ldrb	w14, [sp, #2303]
	add	x8, x8, x9
	add	x9, x10, x13
	stp	x12, x11, [sp, #408]
	ldrb	w11, [sp, #2304]
	add	x8, x8, x9
	ldrb	w12, [sp, #2305]
	stp	x14, x13, [sp, #376]
	ldrb	w10, [sp, #2306]
	ldrb	w13, [sp, #2307]
	add	x9, x14, x11
	ldrb	w15, [sp, #2308]
	ldrb	w16, [sp, #2309]
	add	x9, x9, x12
	stp	x12, x11, [sp, #360]
	ldrb	w11, [sp, #2310]
	add	x9, x9, x10
	ldrb	w14, [sp, #2311]
	ldrb	w12, [sp, #2312]
	add	x8, x8, x9
	ldrb	w17, [sp, #2313]
	stp	x13, x10, [sp, #344]
	add	x10, x13, x15
	ldrb	w18, [sp, #2314]
	add	x10, x10, x16
	ldrb	w0, [sp, #2315]
	stp	x14, x11, [sp, #312]
	add	x10, x10, x11
	add	x11, x12, x17
	stp	x16, x15, [sp, #328]
	ldrb	w13, [sp, #2316]
	ldrb	w16, [sp, #2318]
	add	x11, x11, x18
	ldrb	w1, [sp, #2319]
	ldrb	w15, [sp, #2317]
	add	x9, x10, x14
	ldrb	w2, [sp, #2320]
	add	x10, x11, x0
	ldrb	w3, [sp, #2321]
	add	x8, x8, x9
	add	x9, x10, x13
	add	x10, x16, x1
	stp	x17, x12, [sp, #296]
	ldrb	w12, [sp, #2322]
	ldrb	w17, [sp, #2323]
	stp	x0, x18, [sp, #280]
	ldrb	w18, [sp, #2325]
	ldrb	w11, [sp, #2326]
	add	x9, x9, x15
	add	x10, x10, x2
	stp	x15, x13, [sp, #264]
	add	x8, x8, x9
	ldrb	w13, [sp, #2327]
	add	x9, x10, x3
	stp	x17, x12, [sp, #216]
	add	x9, x9, x12
	ldrb	w12, [sp, #2328]
	add	x10, x18, x11
	stp	x11, x18, [sp, #200]
	ldrb	w11, [sp, #2329]
	add	x10, x10, x13
	stp	x12, x13, [sp, #184]
	ldrb	w14, [sp, #2324]
	add	x10, x10, x12
	ldrb	w13, [sp, #2330]
	ldrb	w12, [sp, #2334]
	add	x9, x9, x17
	str	x11, [sp, #176]
	add	x10, x10, x11
	ldrb	w11, [sp, #2333]
	str	x14, [sp, #128]
	add	x9, x9, x14
	stp	x13, x12, [sp, #152]
	add	x10, x10, x13
	ldrb	w13, [sp, #2335]
	ldrb	w14, [sp, #2336]
	ldrb	w15, [sp, #2331]
	str	x11, [sp, #168]
	add	x11, x11, x12
	ldrb	w12, [sp, #2337]
	add	x8, x8, x9
	stp	x14, x13, [sp, #136]
	add	x11, x11, x13
	ldrb	w13, [sp, #2332]
	add	x9, x10, x15
	add	x10, x11, x14
	ldrb	w14, [sp, #2339]
	str	x13, [sp, #88]
	add	x9, x9, x13
	ldrb	w13, [sp, #2338]
	stp	x12, x15, [sp, #112]
	add	x10, x10, x12
	ldrb	w11, [sp, #2342]
	ldrb	w12, [sp, #2343]
	add	x8, x8, x9
	stp	x14, x13, [sp, #72]
	add	x9, x10, x13
	ldrb	w13, [sp, #2344]
	ldrb	w30, [sp, #2340]
	add	x9, x9, x14
	ldrb	w14, [sp, #2345]
	add	x10, x11, x12
	stp	x12, x11, [sp, #96]
	add	x10, x10, x13
	ldrb	w12, [sp, #2346]
	stp	x14, x13, [sp, #56]
	add	x10, x10, x14
	ldrb	w13, [sp, #2347]
	add	x10, x10, x12
	ldrb	w14, [sp, #2348]
	ldrb	w11, [sp, #2341]
	stp	x13, x12, [sp, #40]
	add	x12, x10, x13
	ldrb	w10, [sp, #2349]
	add	x12, x12, x14
	ldrb	w17, [sp, #2352]
	ldrb	w18, [sp, #2353]
	stp	x1, x16, [sp, #248]
	add	x9, x9, x30
	add	x16, x12, x10
	str	x14, [sp, #32]
	ldrb	w14, [sp, #2350]
	ldrb	w12, [sp, #2354]
	add	x9, x9, x11
	stp	x18, x17, [sp, #16]
	add	x17, x17, x18
	stp	x3, x2, [sp, #232]
	ldrb	w15, [sp, #2351]
	ldrb	w13, [sp, #2355]
	add	x3, x8, x9
	add	x8, x16, x14
	add	x9, x17, x12
	ldrb	w16, [sp, #2363]
	ldrb	w17, [sp, #2364]
	ldrb	w21, [sp, #2356]
	ldrb	w18, [sp, #2365]
	add	x23, x8, x15
	add	x8, x9, x13
	ldrb	w1, [sp, #2357]
	ldrb	w0, [sp, #2366]
	add	x9, x16, x17
	add	x8, x8, x21
	ldrb	w2, [sp, #2358]
	add	x9, x9, x18
	ldrb	w4, [sp, #2367]
	add	x8, x8, x1
	add	x9, x9, x0
	ldrb	w22, [sp, #2359]
	ldrb	w5, [sp, #2368]
	add	x8, x8, x2
	add	x9, x9, x4
	ldrb	w28, [sp, #2360]
	ldrb	w6, [sp, #2369]
	add	x8, x8, x22
	add	x9, x9, x5
	ldrb	w7, [sp, #2370]
	add	x24, x8, x28
	add	x8, x9, x6
	ldrb	w19, [sp, #2371]
	add	x9, x8, x7
	ldrb	w8, [sp, #2361]
	ldrb	w26, [sp, #2372]
	add	x25, x9, x19
	ldrb	w9, [sp, #2362]
	ldrb	w27, [sp, #2373]
	add	x24, x24, x8
	add	x25, x25, x26
	ldrb	w29, [sp, #2374]
	add	x3, x3, x23
	add	x23, x24, x9
	add	x24, x25, x27
	add	x23, x3, x23
	add	x24, x24, x29
	ldrb	w3, [sp, #2375]
	add	x23, x23, x24
	add	x23, x23, x3
	cmp	x23, #160
	ldr	w23, [sp, #468]
	rev	w23, w23
	b.ne	.LBB8_12
	str	w23, [sp, #452]
	ldr	x23, [sp, #400]
	mov	w24, wzr
	strb	w11, [sp, #517]
	ldr	x11, [sp, #104]
	mov	x25, xzr
	strb	w23, [sp, #472]
	ldr	x23, [sp, #392]
	strb	w11, [sp, #518]
	ldr	x11, [sp, #96]
	strb	w23, [sp, #473]
	ldr	x23, [sp, #432]
	strb	w11, [sp, #519]
	ldr	x11, [sp, #64]
	strb	w23, [sp, #474]
	ldr	x23, [sp, #424]
	strb	w11, [sp, #520]
	ldr	x11, [sp, #56]
	strb	w23, [sp, #475]
	ldr	x23, [sp, #416]
	strb	w11, [sp, #521]
	ldr	x11, [sp, #48]
	strb	w23, [sp, #476]
	ldr	x23, [sp, #408]
	strb	w11, [sp, #522]
	ldr	x11, [sp, #40]
	strb	w23, [sp, #477]
	ldr	x23, [sp, #384]
	strb	w10, [sp, #525]
	strb	w23, [sp, #478]
	ldr	x23, [sp, #376]
	strb	w8, [sp, #537]
	ldr	x8, [sp, #440]
	strb	w23, [sp, #479]
	ldr	x23, [sp, #368]
	strb	w11, [sp, #523]
	ldp	x10, x11, [sp, #24]
	strb	w23, [sp, #480]
	ldr	x23, [sp, #360]
	strb	w10, [sp, #528]
	ldr	x10, [sp, #16]
	strb	w23, [sp, #481]
	ldr	x23, [sp, #352]
	strb	w21, [sp, #532]
	add	x21, x8, #1624
	strb	w23, [sp, #482]
	ldr	x23, [sp, #344]
	strb	w26, [sp, #548]
	add	x26, x8, #24
	strb	w23, [sp, #483]
	ldp	x23, x8, [sp, #328]
	strb	w27, [sp, #549]
	add	x27, sp, #472
	strb	w8, [sp, #484]
	strb	w30, [sp, #516]
	strb	w23, [sp, #485]
	ldr	x23, [sp, #320]
	strb	w11, [sp, #524]
	strb	w23, [sp, #486]
	ldr	x23, [sp, #312]
	strb	w14, [sp, #526]
	strb	w23, [sp, #487]
	ldr	x23, [sp, #304]
	strb	w15, [sp, #527]
	strb	w23, [sp, #488]
	ldr	x23, [sp, #296]
	strb	w10, [sp, #529]
	strb	w23, [sp, #489]
	ldr	x23, [sp, #288]
	strb	w12, [sp, #530]
	strb	w23, [sp, #490]
	ldr	x23, [sp, #280]
	strb	w13, [sp, #531]
	strb	w23, [sp, #491]
	ldr	x23, [sp, #272]
	strb	w1, [sp, #533]
	strb	w23, [sp, #492]
	ldr	x23, [sp, #264]
	strb	w2, [sp, #534]
	strb	w23, [sp, #493]
	ldr	x23, [sp, #256]
	strb	w22, [sp, #535]
	strb	w23, [sp, #494]
	ldr	x23, [sp, #248]
	strb	w28, [sp, #536]
	strb	w23, [sp, #495]
	ldr	x23, [sp, #240]
	strb	w9, [sp, #538]
	strb	w23, [sp, #496]
	ldr	x23, [sp, #232]
	strb	w16, [sp, #539]
	strb	w23, [sp, #497]
	ldr	x23, [sp, #224]
	strb	w17, [sp, #540]
	strb	w23, [sp, #498]
	ldr	x23, [sp, #216]
	strb	w18, [sp, #541]
	strb	w23, [sp, #499]
	ldr	x23, [sp, #128]
	strb	w0, [sp, #542]
	strb	w23, [sp, #500]
	ldr	x23, [sp, #208]
	strb	w4, [sp, #543]
	strb	w23, [sp, #501]
	ldr	x23, [sp, #200]
	strb	w5, [sp, #544]
	strb	w23, [sp, #502]
	ldr	x23, [sp, #192]
	strb	w6, [sp, #545]
	strb	w23, [sp, #503]
	ldr	x23, [sp, #184]
	strb	w7, [sp, #546]
	strb	w23, [sp, #504]
	ldr	x23, [sp, #176]
	strb	w19, [sp, #547]
	strb	w23, [sp, #505]
	ldr	x23, [sp, #152]
	strb	w29, [sp, #550]
	strb	w23, [sp, #506]
	ldr	x23, [sp, #120]
	strb	w3, [sp, #551]
	strb	w23, [sp, #507]
	ldr	x23, [sp, #88]
	strb	w23, [sp, #508]
	ldr	x23, [sp, #168]
	strb	w23, [sp, #509]
	ldr	x23, [sp, #160]
	strb	w23, [sp, #510]
	ldr	x23, [sp, #144]
	strb	w23, [sp, #511]
	ldr	x23, [sp, #136]
	strb	w23, [sp, #512]
	ldr	x23, [sp, #112]
	strb	w23, [sp, #513]
	ldr	x23, [sp, #80]
	strb	w23, [sp, #514]
	ldr	x23, [sp, #72]
	strb	w23, [sp, #515]
	b	.LBB8_5
.LBB8_4:
	ldr	x8, [sp, #2272]
	ldr	x9, [sp, #2280]
	add	x1, sp, #2296
	ldr	w10, [sp, #2288]
	mov	w2, #20
	str	x8, [sp, #2296]
	add	x8, sp, #672
	add	x0, x8, x25
	str	x9, [sp, #2304]
	str	w10, [sp, #2312]
	bl	memcpy
	add	x25, x25, #20
	mov	w8, #16777216
	cmp	x25, #1600
	add	w24, w24, w8
	b.eq	.LBB8_9
.LBB8_5:
	add	x8, x26, x25
	add	x9, x26, x25
	add	x16, x26, x25
	ldrb	w10, [x8, #17]
	ldrb	w11, [x9, #16]!
	ldrb	w12, [x9, #2]
	ldrb	w14, [x8, #2]
	ldrb	w9, [x9, #3]
	ldrb	w13, [x8, #1]
	ldrb	w15, [x8]
	orr	w10, w11, w10, lsl #8
	lsl	w11, w12, #16
	ldrb	w12, [x8, #3]
	lsl	x14, x14, #16
	ldrb	w17, [x8, #5]
	ldrb	w18, [x16, #4]!
	orr	w9, w11, w9, lsl #24
	orr	x11, x15, x13, lsl #8
	orr	x12, x14, x12, lsl #24
	ldrb	w14, [x16, #2]
	add	x15, x26, x25
	orr	w13, w18, w17, lsl #8
	ldrb	w17, [x15, #8]!
	ldrb	w16, [x16, #3]
	lsl	w14, w14, #16
	ldrb	w18, [x15, #3]
	ldrb	w0, [x15, #2]
	ldrb	w1, [x15, #4]!
	ldrb	w2, [x15, #2]
	orr	w14, w14, w16, lsl #24
	ldrb	w16, [x8, #9]
	lsl	x0, x0, #16
	ldrb	w8, [x8, #13]
	ldrb	w15, [x15, #3]
	lsl	w2, w2, #16
	orr	x11, x12, x11
	orr	x12, x17, x16, lsl #8
	orr	x16, x0, x18, lsl #24
	orr	w13, w14, w13
	orr	w8, w1, w8, lsl #8
	orr	w14, w2, w15, lsl #24
	orr	w9, w9, w10
	orr	x10, x11, x13, lsl #32
	orr	x11, x16, x12
	ldrb	w19, [x27], #1
	orr	w8, w14, w8
	orr	x8, x11, x8, lsl #32
	str	w9, [sp, #2288]
	cmp	x19, #2
	str	x10, [sp, #2272]
	str	x8, [sp, #2280]
	b.hi	.LBB8_4
	ldr	w8, [sp, #468]
	lsr	w29, w24, #16
	add	x0, sp, #2296
	mov	w1, wzr
	mov	w2, #344
	strh	wzr, [sp, #2648]
	lsr	w22, w8, #16
	strh	w8, [sp, #2650]
	lsl	w8, w19, #8
	str	xzr, [sp, #2640]
	add	x28, x19, #1
	strh	w22, [sp, #2652]
	strh	w24, [sp, #2654]
	strh	w29, [sp, #2656]
	strh	wzr, [sp, #2658]
	strh	w8, [sp, #2660]
	bl	memset
	add	x0, sp, #2296
	mov	x1, x20
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #2640
	mov	w2, #22
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #2272
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #552
	add	x1, sp, #2296
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	ldrb	w8, [sp, #570]
	ldrb	w9, [sp, #569]
	add	x5, sp, #552
	ldrb	w10, [sp, #568]
	ldrb	w11, [sp, #558]
	add	x18, x5, #8
	ldrb	w12, [sp, #557]
	ldrb	w13, [sp, #556]
	lsl	w8, w8, #16
	lsl	w11, w11, #16
	ldrb	w14, [sp, #571]
	ldrb	w15, [sp, #559]
	orr	w9, w10, w9, lsl #8
	orr	w10, w13, w12, lsl #8
	ldrb	w12, [sp, #554]
	ldrb	w17, [sp, #562]
	ldrb	w0, [x18, #4]!
	ldrb	w1, [x18, #2]
	orr	w8, w8, w14, lsl #24
	orr	w11, w11, w15, lsl #24
	ldrb	w13, [sp, #553]
	ldrb	w14, [sp, #552]
	ldrb	w15, [sp, #555]
	lsl	x12, x12, #16
	ldrb	w16, [sp, #561]
	ldrb	w2, [sp, #560]
	ldrb	w3, [sp, #563]
	lsl	x17, x17, #16
	ldrb	w4, [sp, #565]
	ldrb	w18, [x18, #3]
	lsl	w1, w1, #16
	orr	x13, x14, x13, lsl #8
	orr	x12, x12, x15, lsl #24
	orr	x14, x2, x16, lsl #8
	orr	x15, x17, x3, lsl #24
	orr	w16, w0, w4, lsl #8
	orr	w17, w1, w18, lsl #24
	orr	w8, w8, w9
	orr	w9, w11, w10
	orr	x10, x12, x13
	str	w8, [sp, #2288]
	orr	x9, x10, x9, lsl #32
	orr	x10, x15, x14
	orr	w11, w17, w16
	orr	x8, x10, x11, lsl #32
	cmp	x28, #3
	add	x23, x5, #8
	str	x9, [sp, #2272]
	str	x8, [sp, #2280]
	b.eq	.LBB8_4
	ldr	w8, [sp, #468]
	add	x0, sp, #2296
	mov	w1, wzr
	mov	w2, #344
	strh	wzr, [sp, #2648]
	add	x19, x19, #2
	strh	w8, [sp, #2650]
	lsl	w8, w28, #8
	str	xzr, [sp, #2640]
	strh	w22, [sp, #2652]
	strh	w24, [sp, #2654]
	strh	w29, [sp, #2656]
	strh	wzr, [sp, #2658]
	strh	w8, [sp, #2660]
	bl	memset
	add	x0, sp, #2296
	mov	x1, x20
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #2640
	mov	w2, #22
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #2272
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #552
	add	x1, sp, #2296
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	ldrb	w8, [sp, #570]
	ldrb	w9, [sp, #569]
	cmp	x19, #3
	ldrb	w10, [sp, #568]
	ldrb	w11, [sp, #558]
	ldrb	w12, [sp, #571]
	ldrb	w13, [sp, #557]
	lsl	w8, w8, #16
	ldrb	w14, [sp, #556]
	lsl	w11, w11, #16
	ldrb	w15, [sp, #559]
	orr	w9, w10, w9, lsl #8
	ldrb	w10, [sp, #554]
	ldrb	w17, [sp, #562]
	orr	w13, w14, w13, lsl #8
	ldrb	w18, [x23, #4]!
	ldrb	w0, [x23, #2]
	orr	w8, w8, w12, lsl #24
	orr	w11, w11, w15, lsl #24
	ldrb	w12, [sp, #553]
	ldrb	w14, [sp, #552]
	ldrb	w15, [sp, #555]
	lsl	x10, x10, #16
	ldrb	w16, [sp, #561]
	ldrb	w1, [sp, #560]
	ldrb	w2, [sp, #563]
	lsl	x17, x17, #16
	ldrb	w3, [sp, #565]
	ldrb	w4, [x23, #3]
	lsl	w0, w0, #16
	orr	x12, x14, x12, lsl #8
	orr	x10, x10, x15, lsl #24
	orr	x14, x1, x16, lsl #8
	orr	x15, x17, x2, lsl #24
	orr	w16, w18, w3, lsl #8
	orr	w17, w0, w4, lsl #24
	orr	w8, w8, w9
	orr	w9, w11, w13
	orr	x10, x10, x12
	str	w8, [sp, #2288]
	orr	x9, x10, x9, lsl #32
	orr	x10, x15, x14
	orr	w11, w17, w16
	orr	x8, x10, x11, lsl #32
	str	x9, [sp, #2272]
	str	x8, [sp, #2280]
	b.eq	.LBB8_4
	ldr	w8, [sp, #468]
	add	x0, sp, #2296
	mov	w1, wzr
	mov	w2, #344
	strh	wzr, [sp, #2648]
	strh	w8, [sp, #2650]
	lsl	w8, w19, #8
	str	xzr, [sp, #2640]
	strh	w22, [sp, #2652]
	strh	w24, [sp, #2654]
	strh	w29, [sp, #2656]
	strh	wzr, [sp, #2658]
	strh	w8, [sp, #2660]
	bl	memset
	add	x0, sp, #2296
	mov	x1, x20
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #2640
	mov	w2, #22
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #2272
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #552
	add	x1, sp, #2296
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	ldrb	w8, [sp, #570]
	ldrb	w9, [sp, #569]
	add	x18, sp, #552
	ldrb	w10, [sp, #568]
	ldrb	w11, [sp, #558]
	add	x18, x18, #8
	ldrb	w12, [sp, #557]
	ldrb	w13, [sp, #556]
	lsl	w8, w8, #16
	lsl	w11, w11, #16
	ldrb	w14, [sp, #571]
	ldrb	w15, [sp, #559]
	orr	w9, w10, w9, lsl #8
	orr	w10, w13, w12, lsl #8
	ldrb	w12, [sp, #554]
	ldrb	w17, [sp, #562]
	ldrb	w0, [x18, #4]!
	ldrb	w1, [x18, #2]
	orr	w8, w8, w14, lsl #24
	orr	w11, w11, w15, lsl #24
	ldrb	w13, [sp, #553]
	ldrb	w14, [sp, #552]
	ldrb	w15, [sp, #555]
	lsl	x12, x12, #16
	ldrb	w16, [sp, #561]
	ldrb	w2, [sp, #560]
	ldrb	w3, [sp, #563]
	lsl	x17, x17, #16
	ldrb	w4, [sp, #565]
	ldrb	w18, [x18, #3]
	lsl	w1, w1, #16
	orr	x13, x14, x13, lsl #8
	orr	x12, x12, x15, lsl #24
	orr	x14, x2, x16, lsl #8
	orr	x15, x17, x3, lsl #24
	orr	w16, w0, w4, lsl #8
	orr	w17, w1, w18, lsl #24
	orr	w8, w8, w9
	orr	w9, w11, w10
	orr	x10, x12, x13
	str	w8, [sp, #2288]
	orr	x9, x10, x9, lsl #32
	orr	x10, x15, x14
	orr	w11, w17, w16
	orr	x8, x10, x11, lsl #32
	str	x9, [sp, #2272]
	str	x8, [sp, #2280]
	b	.LBB8_4
.LBB8_9:
	ldr	w10, [sp, #468]
	mov	w8, #256
	add	x0, sp, #2296
	mov	w1, wzr
	mov	w2, #344
	str	xzr, [sp, #552]
	lsr	w9, w10, #16
	strh	w8, [sp, #560]
	add	x19, sp, #2296
	strh	w10, [sp, #562]
	strh	w9, [sp, #564]
	strh	wzr, [sp, #568]
	strh	wzr, [sp, #566]
	strh	wzr, [sp, #572]
	strh	wzr, [sp, #570]
	bl	memset
	add	x0, sp, #2296
	mov	x1, x20
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #552
	mov	w2, #22
	add	x23, sp, #552
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2296
	add	x1, sp, #672
	mov	w2, #1600
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #2640
	add	x1, sp, #2296
	add	x22, sp, #2640
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	ldr	w27, [sp, #452]
	mov	w24, #1
	mov	w25, #640
	mov	w26, #512
.LBB8_10:
	tst	w27, #0x1
	csel	x8, x22, x21, eq
	mov	x17, x8
	ldrb	w9, [x8, #17]
	ldrb	w10, [x8, #1]
	ldrb	w18, [x17, #16]!
	ldrb	w0, [x17, #2]
	ldrb	w11, [x8]
	ldrb	w13, [x8, #2]
	ldrb	w17, [x17, #3]
	lsl	w0, w0, #16
	mov	x15, x8
	mov	x1, x8
	ldrb	w12, [x8, #3]
	orr	x10, x11, x10, lsl #8
	lsl	x11, x13, #16
	orr	w9, w18, w9, lsl #8
	ldrb	w13, [x15, #4]!
	orr	w17, w0, w17, lsl #24
	ldrb	w18, [x1, #8]!
	ldrb	w0, [x15, #2]
	ldrb	w2, [x1, #3]
	ldrb	w3, [x1, #2]
	ldrb	w4, [x1, #4]!
	ldrb	w5, [x1, #2]
	ldrb	w14, [x8, #5]
	orr	x11, x11, x12, lsl #24
	ldrb	w12, [x15, #3]
	lsl	w15, w0, #16
	ldrb	w16, [x8, #9]
	ldrb	w8, [x8, #13]
	lsl	x0, x3, #16
	ldrb	w1, [x1, #3]
	lsl	w3, w5, #16
	orr	w13, w13, w14, lsl #8
	orr	w12, w15, w12, lsl #24
	orr	x14, x18, x16, lsl #8
	orr	x15, x0, x2, lsl #24
	orr	w8, w4, w8, lsl #8
	orr	w16, w3, w1, lsl #24
	orr	x10, x11, x10
	orr	w11, w12, w13
	orr	w9, w17, w9
	orr	x10, x10, x11, lsl #32
	orr	x11, x15, x14
	orr	w8, w16, w8
	orr	x8, x11, x8, lsl #32
	csel	x1, x21, x22, eq
	add	x0, x19, #20
	mov	w2, #20
	str	w9, [sp, #2312]
	str	x10, [sp, #2296]
	str	x8, [sp, #2304]
	bl	memcpy
	lsr	w27, w27, #1
	rev	w8, w24
	add	x0, sp, #672
	lsr	w9, w8, #16
	strh	w8, [sp, #486]
	mov	w1, wzr
	rev	w10, w27
	mov	w2, #344
	str	xzr, [sp, #472]
	lsr	w8, w10, #16
	str	w26, [sp, #480]
	strh	wzr, [sp, #484]
	strh	w9, [sp, #488]
	strh	w8, [sp, #492]
	strh	w10, [sp, #490]
	bl	memset
	add	x0, sp, #672
	mov	x1, x20
	mov	w2, #20
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #672
	add	x1, sp, #472
	mov	w2, #22
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #672
	add	x1, sp, #2296
	mov	w2, #40
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	add	x0, sp, #552
	add	x1, sp, #672
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	ldrb	w8, [sp, #570]
	ldrb	w9, [sp, #569]
	add	x18, x23, #8
	ldrb	w10, [sp, #568]
	ldrb	w11, [sp, #558]
	subs	x25, x25, #20
	ldrb	w12, [sp, #557]
	ldrb	w13, [sp, #556]
	lsl	w8, w8, #16
	lsl	w11, w11, #16
	ldrb	w14, [sp, #571]
	ldrb	w15, [sp, #559]
	orr	w9, w10, w9, lsl #8
	orr	w10, w13, w12, lsl #8
	ldrb	w12, [sp, #554]
	ldrb	w17, [sp, #562]
	ldrb	w0, [x18, #4]!
	ldrb	w1, [x18, #2]
	orr	w8, w8, w14, lsl #24
	orr	w11, w11, w15, lsl #24
	ldrb	w13, [sp, #553]
	ldrb	w14, [sp, #552]
	ldrb	w15, [sp, #555]
	lsl	x12, x12, #16
	ldrb	w16, [sp, #561]
	ldrb	w2, [sp, #560]
	ldrb	w3, [sp, #563]
	lsl	x17, x17, #16
	ldrb	w4, [sp, #565]
	ldrb	w18, [x18, #3]
	lsl	w1, w1, #16
	orr	x13, x14, x13, lsl #8
	orr	x12, x12, x15, lsl #24
	orr	x14, x2, x16, lsl #8
	orr	x15, x17, x3, lsl #24
	orr	w16, w0, w4, lsl #8
	orr	w17, w1, w18, lsl #24
	orr	w8, w8, w9
	orr	w9, w11, w10
	orr	x10, x12, x13
	str	w8, [sp, #2656]
	orr	x9, x10, x9, lsl #32
	orr	x10, x15, x14
	orr	w11, w17, w16
	orr	x8, x10, x11, lsl #32
	add	x21, x21, #20
	add	w24, w24, #1
	str	x9, [sp, #2640]
	str	x8, [sp, #2648]
	b.ne	.LBB8_10
	add	x0, sp, #2640
	add	x1, x20, #20
	mov	w2, #20
	bl	memcmp
	ldr	w23, [sp, #452]
	cbz	w0, .LBB8_14
.LBB8_12:
	ldr	x9, [sp, #456]
	mov	w8, #6
	strb	w8, [x9]
	str	w23, [x9, #4]
.LBB8_13:
	add	sp, sp, #2672
	.cfi_def_cfa_offset 96
	ldp	x20, x19, [sp, #80]
	ldp	x22, x21, [sp, #64]
	ldp	x24, x23, [sp, #48]
	ldp	x26, x25, [sp, #32]
	ldp	x28, x27, [sp, #16]
	ldp	x29, x30, [sp], #96
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w27
	.cfi_restore w28
	.cfi_restore w30
	.cfi_restore w29
	ret
.LBB8_14:
	.cfi_restore_state
	ldr	x9, [sp, #456]
	mov	w8, #255
	strb	w8, [x9]
	b	.LBB8_13
.Lfunc_end8:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes, .Lfunc_end8-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes
	.cfi_endproc

	.type	.Lanon.6d6c712f80b1f68e733e25162ec49320.2,@object
	.section	.rodata..Lanon.6d6c712f80b1f68e733e25162ec49320.2,"a",@progbits
.Lanon.6d6c712f80b1f68e733e25162ec49320.2:
	.asciz	"\000\022leanXMSS:160-v1\000\000"
	.size	.Lanon.6d6c712f80b1f68e733e25162ec49320.2, 20

	.type	.Lanon.6d6c712f80b1f68e733e25162ec49320.3,@object
	.section	.rodata..Lanon.6d6c712f80b1f68e733e25162ec49320.3,"a",@progbits
	.p2align	3, 0x0
.Lanon.6d6c712f80b1f68e733e25162ec49320.3:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.6d6c712f80b1f68e733e25162ec49320.3, 192

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
