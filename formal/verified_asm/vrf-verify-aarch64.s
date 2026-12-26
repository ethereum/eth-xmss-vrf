	.file	"vrf_verify_asm.332e743eb10de5c0-cgu.0"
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
	subs	x2, x2, #1
	strb	w9, [x8], #1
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
	cbz	x2, .LBB2_8
	cmp	x2, #3
	b.hi	.LBB2_3
	mov	x8, xzr
	b	.LBB2_6
.LBB2_3:
	and	x8, x2, #0xfffffffffffffffc
	add	x9, x0, #3
	and	x10, x2, #0xfffffffffffffffc
.LBB2_4:
	subs	x10, x10, #4
	sturb	w1, [x9, #-3]
	sturb	w1, [x9, #-2]
	sturb	w1, [x9, #-1]
	strb	w1, [x9], #4
	b.ne	.LBB2_4
	cmp	x2, x8
	b.eq	.LBB2_8
.LBB2_6:
	sub	x9, x2, x8
	add	x8, x0, x8
.LBB2_7:
	subs	x9, x9, #1
	strb	w1, [x8], #1
	b.ne	.LBB2_7
.LBB2_8:
	ret
.Lfunc_end2:
	.size	memset, .Lfunc_end2-memset
	.cfi_endproc

	.section	.text.vrf_verify_unchecked,"ax",@progbits
	.globl	vrf_verify_unchecked
	.p2align	2
	.type	vrf_verify_unchecked,@function
vrf_verify_unchecked:
.Lfunc_begin3:
	.cfi_startproc
	str	x29, [sp, #-64]!
	.cfi_def_cfa_offset 64
	stp	x30, x23, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w30, -48
	.cfi_offset w29, -64
	sub	sp, sp, #1488
	.cfi_def_cfa_offset 1552
	ldr	xzr, [sp]
	mov	x20, x2
	mov	x19, x1
	mov	x1, x0
	mov	x0, sp
	mov	w2, #40
	mov	w21, #40
	bl	memcpy
	add	x22, sp, #40
	mov	x1, x20
	mov	w2, #40
	add	x0, x22, #1280
	add	x23, x22, #1280
	bl	memcpy
	add	x0, sp, #40
	add	x1, x20, #40
	mov	w2, #1280
	mov	w20, #1280
	bl	memcpy
	adrp	x8, .Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.3
	add	x8, x8, :lo12:.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.3
	mov	w9, #8
	str	x8, [sp, #1400]
	add	x8, sp, #1496
	add	x0, sp, #1400
	add	x2, sp, #1448
	mov	w1, #3
	str	x19, [sp, #1496]
	str	x9, [sp, #1408]
	str	x23, [sp, #1416]
	str	x21, [sp, #1424]
	str	x8, [sp, #1432]
	str	x9, [sp, #1440]
	str	xzr, [sp, #1480]
	str	xzr, [sp, #1472]
	str	xzr, [sp, #1464]
	str	xzr, [sp, #1456]
	str	xzr, [sp, #1448]
	bl	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256
	add	x0, sp, #1360
	add	x1, sp, #1448
	mov	w2, #40
	add	x23, sp, #1360
	bl	memcpy
.LBB3_1:
	tst	x19, #0x1
	add	x0, sp, #1448
	add	x2, sp, #1400
	csel	x8, x23, x22, eq
	mov	w1, #2
	str	x21, [sp, #1456]
	str	x8, [sp, #1448]
	csel	x8, x22, x23, eq
	lsr	x19, x19, #1
	str	x8, [sp, #1464]
	str	x21, [sp, #1472]
	str	xzr, [sp, #1432]
	str	xzr, [sp, #1424]
	str	xzr, [sp, #1416]
	str	xzr, [sp, #1408]
	str	xzr, [sp, #1400]
	bl	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256
	add	x0, sp, #1360
	add	x1, sp, #1400
	mov	w2, #40
	bl	memcpy
	subs	x20, x20, #40
	add	x22, x22, #40
	b.ne	.LBB3_1
	add	x0, sp, #1360
	mov	x1, sp
	mov	w2, #40
	bl	memcmp
	cmp	w0, #0
	cset	w0, eq
	add	sp, sp, #1488
	.cfi_def_cfa_offset 64
	ldp	x20, x19, [sp, #48]
	ldp	x22, x21, [sp, #32]
	ldp	x30, x23, [sp, #16]
	ldr	x29, [sp], #64
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end3:
	.size	vrf_verify_unchecked, .Lfunc_end3-vrf_verify_unchecked
	.cfi_endproc

	.section	.text.vrf_verify,"ax",@progbits
	.globl	vrf_verify
	.p2align	2
	.type	vrf_verify,@function
vrf_verify:
.Lfunc_begin4:
	.cfi_startproc
	cbz	x1, .LBB4_7
	cbz	x0, .LBB4_8
	cmp	x1, #40
	b.ne	.LBB4_7
	cbz	x4, .LBB4_9
	cbz	x3, .LBB4_10
	cmp	x4, #1320
	b.ne	.LBB4_9
	str	x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset w30, -16
	mov	x1, x2
	mov	x2, x3
	bl	vrf_verify_unchecked
	eor	w0, w0, #0x1
	ldr	x30, [sp], #16
	.cfi_def_cfa_offset 0
	.cfi_restore w30
	ret
.LBB4_7:
	mov	w0, #3
	ret
.LBB4_8:
	mov	w0, #2
	ret
.LBB4_9:
	mov	w0, #5
	ret
.LBB4_10:
	mov	w0, #4
	ret
.Lfunc_end4:
	.size	vrf_verify, .Lfunc_end4-vrf_verify
	.cfi_endproc

	.section	.text._RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256,"ax",@progbits
	.p2align	2
	.type	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256,@function
_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256:
.Lfunc_begin5:
	.cfi_startproc
	sub	sp, sp, #400
	.cfi_def_cfa_offset 400
	stp	x29, x30, [sp, #352]
	stp	x22, x21, [sp, #368]
	stp	x20, x19, [sp, #384]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w30, -40
	.cfi_offset w29, -48
	mov	x19, x2
	mov	x21, x1
	mov	x20, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #344
	add	x22, sp, #8
	bl	memset
	ldp	x1, x2, [x20]
	add	x0, sp, #8
	bl	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update
	ldp	x1, x2, [x20, #16]
	add	x0, sp, #8
	bl	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update
	cmp	x21, #2
	b.eq	.LBB5_2
	ldp	x1, x2, [x20, #32]
	add	x0, sp, #8
	bl	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update
.LBB5_2:
	ldr	x8, [sp, #344]
	mov	w9, #135
	mov	w1, wzr
	cmp	x8, #135
	csel	x8, x8, x9, lo
	mov	w9, #136
	add	x20, x22, x8
	sub	x2, x9, x8
	add	x0, x20, #200
	bl	memset
	ldrb	w9, [x20, #200]
	mov	x8, xzr
	eor	w9, w9, #0x1f
	strb	w9, [x20, #200]
	ldrb	w9, [sp, #343]
	eor	w9, w9, #0x80
	strb	w9, [sp, #343]
.LBB5_3:
	add	x9, x22, x8
	add	x8, x8, #8
	ldr	x10, [x9, #200]
	ldr	x11, [x9]
	cmp	x8, #136
	eor	x10, x10, x11
	str	x10, [x9]
	b.ne	.LBB5_3
	add	x0, sp, #8
	bl	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f
	ldp	x8, x9, [sp, #8]
	ldp	x22, x21, [sp, #368]
	ldp	x29, x30, [sp, #352]
	lsr	x10, x8, #8
	lsr	x11, x8, #16
	lsr	x12, x8, #24
	strb	w8, [x19]
	strb	w10, [x19, #1]
	lsr	x10, x8, #32
	strb	w11, [x19, #2]
	lsr	x11, x8, #40
	strb	w12, [x19, #3]
	lsr	x12, x8, #48
	lsr	x8, x8, #56
	strb	w10, [x19, #4]
	lsr	x10, x9, #16
	strb	w8, [x19, #7]
	lsr	x8, x9, #8
	strb	w11, [x19, #5]
	lsr	x11, x9, #24
	strb	w8, [x19, #9]
	lsr	x8, x9, #32
	strb	w9, [x19, #8]
	strb	w8, [x19, #12]
	lsr	x8, x9, #56
	strb	w10, [x19, #10]
	lsr	x10, x9, #40
	strb	w11, [x19, #11]
	lsr	x11, x9, #48
	strb	w8, [x19, #15]
	ldp	x9, x8, [sp, #24]
	strb	w12, [x19, #6]
	strb	w10, [x19, #13]
	strb	w11, [x19, #14]
	lsr	x10, x9, #8
	lsr	x11, x9, #16
	lsr	x12, x9, #24
	strb	w9, [x19, #16]
	strb	w10, [x19, #17]
	lsr	x10, x9, #32
	strb	w11, [x19, #18]
	lsr	x11, x9, #40
	strb	w12, [x19, #19]
	lsr	x12, x9, #48
	lsr	x9, x9, #56
	strb	w10, [x19, #20]
	lsr	x10, x8, #16
	strb	w9, [x19, #23]
	lsr	x9, x8, #8
	strb	w11, [x19, #21]
	lsr	x11, x8, #24
	strb	w9, [x19, #25]
	lsr	x9, x8, #32
	strb	w8, [x19, #24]
	strb	w10, [x19, #26]
	lsr	x10, x8, #40
	strb	w11, [x19, #27]
	lsr	x11, x8, #48
	lsr	x8, x8, #56
	strb	w9, [x19, #28]
	ldr	x9, [sp, #40]
	strb	w8, [x19, #31]
	lsr	x8, x9, #8
	strb	w10, [x19, #29]
	lsr	x10, x9, #16
	strb	w11, [x19, #30]
	lsr	x11, x9, #24
	strb	w8, [x19, #33]
	lsr	x8, x9, #32
	strb	w10, [x19, #34]
	lsr	x10, x9, #40
	strb	w11, [x19, #35]
	lsr	x11, x9, #48
	strb	w8, [x19, #36]
	lsr	x8, x9, #56
	strb	w12, [x19, #22]
	strb	w9, [x19, #32]
	strb	w10, [x19, #37]
	strb	w11, [x19, #38]
	strb	w8, [x19, #39]
	ldp	x20, x19, [sp, #384]
	add	sp, sp, #400
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end5:
	.size	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256, .Lfunc_end5-_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256
	.cfi_endproc

	.section	.text._RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update,"ax",@progbits
	.p2align	2
	.type	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update,@function
_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update:
.Lfunc_begin6:
	.cfi_startproc
	ldr	x8, [x0, #336]
	mov	w9, #135
	cmp	x2, #0
	ccmp	x8, x9, #2, ne
	b.hi	.LBB6_10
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
	b	.LBB6_3
.LBB6_2:
	cmp	x25, x19
	mov	x9, x25
	b.hs	.LBB6_9
.LBB6_3:
	sub	x10, x24, x8
	sub	x11, x19, x9
	cmp	x10, x11
	csel	x22, x10, x11, lo
	adds	x25, x22, x9
	cset	w10, hs
	cmp	x25, x19
	csinc	w10, w10, wzr, ls
	tbz	w10, #0, .LBB6_5
	add	x8, x22, x8
	cmp	x8, #136
	str	x8, [x20, #336]
	b.lo	.LBB6_2
	b	.LBB6_6
.LBB6_5:
	add	x0, x23, x8
	add	x1, x21, x9
	mov	x2, x22
	bl	memcpy
	ldr	x8, [x20, #336]
	add	x8, x8, x22
	cmp	x8, #136
	str	x8, [x20, #336]
	b.lo	.LBB6_2
.LBB6_6:
	mov	x8, xzr
.LBB6_7:
	add	x9, x20, x8
	add	x8, x8, #8
	ldr	x10, [x9, #200]
	ldr	x11, [x9]
	cmp	x8, #136
	eor	x10, x10, x11
	str	x10, [x9]
	b.ne	.LBB6_7
	mov	x0, x20
	bl	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f
	mov	x8, xzr
	str	xzr, [x20, #336]
	b	.LBB6_2
.LBB6_9:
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
.LBB6_10:
	ret
.Lfunc_end6:
	.size	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update, .Lfunc_end6-_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f,"ax",@progbits
	.p2align	2
	.type	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f,@function
_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f:
.Lfunc_begin7:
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
.LBB7_1:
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
	adrp	x10, .Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.4
	add	x10, x10, :lo12:.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.4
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
	b.ne	.LBB7_1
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
.Lfunc_end7:
	.size	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f, .Lfunc_end7-_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f
	.cfi_endproc

	.type	.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.3,@object
	.section	.rodata.cst8,"aM",@progbits,8
.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.3:
	.ascii	"VRF_LEAF"
	.size	.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.3, 8

	.type	.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.4,@object
	.section	.rodata..Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.4,"a",@progbits
	.p2align	3, 0x0
.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.4:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.cd1ce4244fe4d193b6e26ce35ea2fcb0.4, 192

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
