	.att_syntax
	.file	"xmss_verify_asm.e32738de52cb6f45-cgu.0"
	.section	.text.memcmp,"ax",@progbits
	.globl	memcmp
	.p2align	4
	.type	memcmp,@function
memcmp:
.Lfunc_begin0:
	.cfi_sections .debug_frame
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB0_1
	pushq	%rax
	.cfi_def_cfa_offset 16
	xorl	%ecx, %ecx
	.p2align	4
.LBB0_4:
	movzbl	(%rdi,%rcx), %eax
	movzbl	(%rsi,%rcx), %r8d
	cmpb	%r8b, %al
	jne	.LBB0_7
	#APP
	#NO_APP
	incq	%rcx
	cmpq	%rcx, %rdx
	jne	.LBB0_4
	xorl	%eax, %eax
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	retq
.LBB0_1:
	xorl	%eax, %eax
	retq
.LBB0_7:
	.cfi_def_cfa_offset 16
	subl	%r8d, %eax
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end0:
	.size	memcmp, .Lfunc_end0-memcmp
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	4
	.type	memcpy,@function
memcpy:
.Lfunc_begin1:
	.cfi_startproc
	movq	%rdi, %rax
	testq	%rdx, %rdx
	je	.LBB1_4
	pushq	%rax
	.cfi_def_cfa_offset 16
	xorl	%ecx, %ecx
	.p2align	4
.LBB1_2:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	#APP
	#NO_APP
	incq	%rcx
	cmpq	%rcx, %rdx
	jne	.LBB1_2
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
.LBB1_4:
	retq
.Lfunc_end1:
	.size	memcpy, .Lfunc_end1-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	4
	.type	memset,@function
memset:
.Lfunc_begin2:
	.cfi_startproc
	movq	%rdi, %rax
	testq	%rdx, %rdx
	je	.LBB2_4
	pushq	%rax
	.cfi_def_cfa_offset 16
	xorl	%ecx, %ecx
	.p2align	4
.LBB2_2:
	movb	%sil, (%rax,%rcx)
	#APP
	#NO_APP
	incq	%rcx
	cmpq	%rcx, %rdx
	jne	.LBB2_2
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
.LBB2_4:
	retq
.Lfunc_end2:
	.size	memset, .Lfunc_end2-memset
	.cfi_endproc

	.section	.text.xmss_verify,"ax",@progbits
	.globl	xmss_verify
	.p2align	4
	.type	xmss_verify,@function
xmss_verify:
.Lfunc_begin3:
	.cfi_startproc
	movl	$3, %eax
	testq	%rsi, %rsi
	je	.LBB3_3
	testq	%rdi, %rdi
	je	.LBB3_2
	cmpq	$40, %rsi
	jne	.LBB3_3
	movl	$5, %eax
	testq	%rcx, %rcx
	je	.LBB3_3
	testq	%rdx, %rdx
	je	.LBB3_7
	cmpq	$40, %rcx
	jne	.LBB3_3
	movl	$7, %eax
	testq	%r9, %r9
	je	.LBB3_3
	testq	%r8, %r8
	je	.LBB3_11
	cmpq	$2264, %r9
	jne	.LBB3_3
	subq	$24, %rsp
	.cfi_def_cfa_offset 32
	movq	%rsp, %rax
	movq	%rdi, %rsi
	movq	%rax, %rdi
	movq	%r8, %rcx
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes
	xorl	%eax, %eax
	cmpb	$-1, (%rsp)
	setne	%al
	addq	$24, %rsp
	.cfi_def_cfa_offset 8
	retq
.LBB3_2:
	movl	$2, %eax
.LBB3_3:
	retq
.LBB3_7:
	movl	$4, %eax
	retq
.LBB3_11:
	movl	$6, %eax
	retq
.Lfunc_end3:
	.size	xmss_verify, .Lfunc_end3-xmss_verify
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,"ax",@progbits
	.p2align	4
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update:
.Lfunc_begin4:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	pushq	%rax
	.cfi_def_cfa_offset 64
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %r15
	movq	336(%rdi), %rdi
	cmpq	$135, %rdi
	ja	.LBB4_8
	movq	%rdx, %rbx
	movq	%rsi, %r14
	xorl	%esi, %esi
	movq	memcpy@GOTPCREL(%rip), %rbp
	jmp	.LBB4_2
	.p2align	4
.LBB4_7:
	movq	%r13, %rsi
	cmpq	%rbx, %r13
	jae	.LBB4_8
.LBB4_2:
	movl	$136, %eax
	subq	%rdi, %rax
	movq	%rbx, %r12
	subq	%rsi, %r12
	cmpq	%r12, %rax
	cmovbq	%rax, %r12
	movq	%r12, %r13
	addq	%rsi, %r13
	setb	%al
	cmpq	%rbx, %r13
	seta	%cl
	orb	%al, %cl
	je	.LBB4_4
	addq	%r12, %rdi
	movq	%rdi, 336(%r15)
	cmpq	$136, %rdi
	jb	.LBB4_7
	jmp	.LBB4_6
	.p2align	4
.LBB4_4:
	leaq	200(%r15), %rax
	addq	%rax, %rdi
	addq	%r14, %rsi
	movq	%r12, %rdx
	callq	*%rbp
	addq	336(%r15), %r12
	movq	%r12, %rdi
	movq	%rdi, 336(%r15)
	cmpq	$136, %rdi
	jb	.LBB4_7
.LBB4_6:
	movq	200(%r15), %rax
	movq	208(%r15), %rcx
	xorq	%rax, (%r15)
	xorq	%rcx, 8(%r15)
	movq	216(%r15), %rax
	xorq	%rax, 16(%r15)
	movq	224(%r15), %rax
	xorq	%rax, 24(%r15)
	movq	232(%r15), %rax
	xorq	%rax, 32(%r15)
	movq	240(%r15), %rax
	xorq	%rax, 40(%r15)
	movq	248(%r15), %rax
	xorq	%rax, 48(%r15)
	movq	256(%r15), %rax
	xorq	%rax, 56(%r15)
	movq	264(%r15), %rax
	xorq	%rax, 64(%r15)
	movq	272(%r15), %rax
	xorq	%rax, 72(%r15)
	movq	280(%r15), %rax
	xorq	%rax, 80(%r15)
	movq	288(%r15), %rax
	xorq	%rax, 88(%r15)
	movq	296(%r15), %rax
	xorq	%rax, 96(%r15)
	movq	304(%r15), %rax
	xorq	%rax, 104(%r15)
	movq	312(%r15), %rax
	xorq	%rax, 112(%r15)
	movq	320(%r15), %rax
	xorq	%rax, 120(%r15)
	movq	328(%r15), %rax
	xorq	%rax, 128(%r15)
	movq	%r15, %rdi
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	movq	$0, 336(%r15)
	xorl	%edi, %edi
	jmp	.LBB4_7
.LBB4_8:
	addq	$8, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end4:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update, .Lfunc_end4-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,"ax",@progbits
	.p2align	4
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f:
.Lfunc_begin5:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$224, %rsp
	.cfi_def_cfa_offset 280
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	(%rdi), %rax
	movq	%rax, 16(%rsp)
	movq	8(%rdi), %rax
	movq	%rax, 104(%rsp)
	movq	80(%rdi), %r15
	movq	120(%rdi), %r14
	movq	160(%rdi), %r13
	movq	88(%rdi), %rcx
	movq	%rcx, 56(%rsp)
	movq	128(%rdi), %rdx
	movq	168(%rdi), %rax
	movq	%rax, 80(%rsp)
	movq	96(%rdi), %r12
	movq	136(%rdi), %rcx
	movq	%rcx, 64(%rsp)
	movq	176(%rdi), %rax
	movq	%rax, 72(%rsp)
	movq	104(%rdi), %rbp
	movq	144(%rdi), %rbx
	movq	184(%rdi), %rax
	movq	%rax, 88(%rsp)
	movq	112(%rdi), %rax
	movq	%rax, (%rsp)
	movq	152(%rdi), %rsi
	movq	192(%rdi), %rcx
	movq	%rcx, 24(%rsp)
	movq	56(%rdi), %r9
	movq	64(%rdi), %r11
	movq	72(%rdi), %rcx
	movq	%rcx, 112(%rsp)
	movq	40(%rdi), %r8
	movq	%r8, 48(%rsp)
	movq	48(%rdi), %r10
	movq	16(%rdi), %r8
	movq	%r8, 96(%rsp)
	movq	24(%rdi), %r8
	movq	%r8, 40(%rsp)
	movq	%rdi, 168(%rsp)
	movq	32(%rdi), %rdi
	movq	%rdi, 8(%rsp)
	xorl	%ecx, %ecx
	.p2align	4
.LBB5_1:
	movq	%r9, 32(%rsp)
	movq	%rbp, 144(%rsp)
	movq	%r15, 152(%rsp)
	movq	%rcx, 216(%rsp)
	movq	48(%rsp), %rcx
	xorq	16(%rsp), %rcx
	movq	%r15, %rax
	xorq	%r14, %rax
	xorq	%rcx, %rax
	movq	%r10, %rcx
	xorq	104(%rsp), %rcx
	movq	56(%rsp), %r8
	xorq	%rdx, %r8
	xorq	%rcx, %r8
	movq	%r12, %r9
	xorq	64(%rsp), %r9
	movq	72(%rsp), %rcx
	xorq	96(%rsp), %rcx
	xorq	%r9, %rcx
	movq	%rsi, %rdi
	movq	%rsi, 160(%rsp)
	movq	%rbp, %rsi
	xorq	%rbx, %rsi
	movq	88(%rsp), %r15
	xorq	40(%rsp), %r15
	xorq	%rsi, %r15
	movq	(%rsp), %rsi
	xorq	%rdi, %rsi
	movq	24(%rsp), %rdi
	xorq	8(%rsp), %rdi
	xorq	%rsi, %rdi
	xorq	%r13, %rax
	xorq	80(%rsp), %r8
	xorq	%r11, %r15
	movq	%r15, %r9
	rolq	%r9
	xorq	%r8, %r9
	movq	%rbx, %rbp
	movq	%rdx, %rbx
	movq	%r8, %rdx
	rolq	%rdx
	movq	%rdi, %rsi
	movq	112(%rsp), %rdi
	xorq	%rdi, %rsi
	xorq	%rsi, %rdx
	movq	16(%rsp), %r8
	xorq	%rdx, %r8
	movq	%r8, 136(%rsp)
	xorq	%rdx, 48(%rsp)
	xorq	%rdx, 152(%rsp)
	xorq	%rdx, %r14
	xorq	%r13, %rdx
	movq	%rdx, 208(%rsp)
	movq	32(%rsp), %rdx
	xorq	%rdx, %rcx
	rolq	%rsi
	xorq	%rcx, %rsi
	movq	%rcx, %r8
	rolq	%r8
	xorq	%rax, %r8
	movq	104(%rsp), %r13
	xorq	%r8, %r13
	xorq	%r8, %r10
	xorq	%r8, 56(%rsp)
	xorq	%r8, %rbx
	movq	%rbx, 200(%rsp)
	xorq	80(%rsp), %r8
	movq	96(%rsp), %rcx
	xorq	%r9, %rcx
	xorq	%r9, %rdx
	movq	%rdx, 32(%rsp)
	xorq	%r9, %r12
	xorq	%r9, 64(%rsp)
	xorq	72(%rsp), %r9
	movq	%r9, 192(%rsp)
	xorq	%rsi, 40(%rsp)
	xorq	%rsi, %r11
	xorq	%rsi, 144(%rsp)
	xorq	%rsi, %rbp
	rolq	%rax
	xorq	88(%rsp), %rsi
	movq	%rsi, 128(%rsp)
	xorq	%r15, %rax
	movq	8(%rsp), %rsi
	xorq	%rax, %rsi
	xorq	%rax, %rdi
	movq	(%rsp), %r9
	xorq	%rax, %r9
	xorq	%rax, 160(%rsp)
	rolq	$21, %rbp
	xorq	24(%rsp), %rax
	movq	%r11, %rbx
	rolq	$55, %rbx
	rolq	$2, %r8
	rolq	$14, %rax
	movq	%rax, %rdx
	movq	%rax, 8(%rsp)
	rolq	$41, %r14
	movq	%r9, %r11
	movq	%r13, (%rsp)
	rolq	$43, %r12
	movq	%rcx, %r15
	rolq	$62, %r15
	rolq	$39, %r11
	movq	%rsi, 120(%rsp)
	rolq	$44, %r10
	movq	%r10, %rax
	notq	%rax
	andq	%r12, %rax
	movq	%rax, 16(%rsp)
	movq	%rbp, %rsi
	notq	%rsi
	andq	%rdx, %rsi
	xorq	%r12, %rsi
	movq	%rsi, 96(%rsp)
	notq	%r12
	andq	%rbp, %r12
	xorq	%r10, %r12
	movq	%r12, 104(%rsp)
	movq	136(%rsp), %r13
	movq	%r13, %r9
	notq	%r9
	andq	%r10, %r9
	movq	%rbx, %rcx
	notq	%rcx
	andq	%r11, %rcx
	xorq	%r15, %rcx
	movq	%rcx, 176(%rsp)
	movq	%r14, %rax
	movq	%r14, %rdx
	notq	%rdx
	movq	%r8, 184(%rsp)
	andq	%r8, %rdx
	xorq	%r11, %rdx
	movq	%rdx, 72(%rsp)
	notq	%r11
	andq	%r14, %r11
	xorq	%rbx, %r11
	movq	%r11, 80(%rsp)
	movq	%r8, %rdx
	notq	%rdx
	andq	%r15, %rdx
	notq	%r15
	andq	%rbx, %r15
	movq	%r15, 24(%rsp)
	movq	152(%rsp), %r11
	rolq	$3, %r11
	movq	40(%rsp), %rsi
	rolq	$28, %rsi
	movq	48(%rsp), %r14
	movq	200(%rsp), %r12
	rolq	$45, %r12
	movq	192(%rsp), %rcx
	rolq	$61, %rcx
	rolq	$20, %rdi
	movq	%rdi, %r8
	notq	%r8
	andq	%r11, %r8
	xorq	%rsi, %r8
	movq	%r8, 48(%rsp)
	movq	%r11, %r10
	movq	%r11, %r15
	notq	%r10
	andq	%r12, %r10
	xorq	%rdi, %r10
	movq	%rcx, %r11
	notq	%r11
	andq	%rsi, %r11
	notq	%rsi
	andq	%rsi, %rdi
	movq	8(%rsp), %rbx
	movq	%rbx, %rsi
	notq	%rsi
	andq	%r13, %rsi
	xorq	%rbp, %rsi
	movq	%rsi, 40(%rsp)
	xorq	%rbx, %r9
	movq	%r9, 8(%rsp)
	movq	32(%rsp), %r8
	movq	%r12, %r9
	notq	%r9
	andq	%rcx, %r9
	xorq	%r15, %r9
	xorq	%r12, %r11
	xorq	%rcx, %rdi
	movq	%rdi, 112(%rsp)
	xorq	%rax, %rdx
	movq	%rdx, 88(%rsp)
	movq	56(%rsp), %rax
	rolq	$10, %rax
	movq	64(%rsp), %rsi
	rolq	$15, %rsi
	rolq	$36, %r14
	movq	%r14, 32(%rsp)
	movq	120(%rsp), %rcx
	rolq	$27, %rcx
	movq	%rcx, 120(%rsp)
	movq	128(%rsp), %rdi
	rolq	$56, %rdi
	movq	%rdi, 128(%rsp)
	notq	%r14
	andq	%rax, %r14
	movq	%rax, %rdx
	notq	%rdx
	andq	%rsi, %rdx
	movq	%rdi, %rbx
	notq	%rbx
	andq	%rcx, %rbx
	xorq	%rsi, %rbx
	notq	%rsi
	andq	%rdi, %rsi
	xorq	%rax, %rsi
	movq	%rsi, 64(%rsp)
	movq	(%rsp), %r13
	rolq	%r13
	rolq	$6, %r8
	movq	160(%rsp), %rcx
	rolq	$8, %rcx
	movq	144(%rsp), %rsi
	rolq	$25, %rsi
	movq	208(%rsp), %rax
	rolq	$18, %rax
	movq	%r8, %r15
	notq	%r15
	andq	%rsi, %r15
	movq	%rcx, %r12
	notq	%r12
	andq	%rax, %r12
	xorq	%rsi, %r12
	notq	%rsi
	andq	%rcx, %rsi
	movq	%rax, %rbp
	notq	%rbp
	movq	%r13, %rdi
	movq	176(%rsp), %r13
	andq	%rdi, %rbp
	xorq	%rcx, %rbp
	xorq	%rdi, %r15
	xorq	%r8, %rsi
	movq	%rsi, 56(%rsp)
	notq	%rdi
	andq	%r8, %rdi
	xorq	%rax, %rdi
	movq	%rdi, (%rsp)
	movq	120(%rsp), %rsi
	xorq	%rsi, %r14
	movq	32(%rsp), %rax
	xorq	%rax, %rdx
	notq	%rsi
	andq	%rax, %rsi
	movq	216(%rsp), %rcx
	xorq	128(%rsp), %rsi
	leaq	.Lanon.590f69a993f0a44395864b73a406d149.3(%rip), %r8
	movq	16(%rsp), %rax
	xorq	(%rcx,%r8), %rax
	movq	24(%rsp), %rdi
	xorq	184(%rsp), %rdi
	movq	%rdi, 24(%rsp)
	xorq	136(%rsp), %rax
	movq	%rax, 16(%rsp)
	addq	$8, %rcx
	cmpq	$192, %rcx
	jne	.LBB5_1
	movq	168(%rsp), %rcx
	movq	48(%rsp), %r8
	movq	%r8, 40(%rcx)
	movq	104(%rsp), %r8
	movq	%r8, 8(%rcx)
	movq	%r10, 48(%rcx)
	movq	96(%rsp), %r8
	movq	%r8, 16(%rcx)
	movq	40(%rsp), %r8
	movq	%r8, 24(%rcx)
	movq	8(%rsp), %r8
	movq	%r8, 32(%rcx)
	movq	16(%rsp), %r8
	movq	%r8, (%rcx)
	movq	%r13, 160(%rcx)
	movq	%r12, 96(%rcx)
	movq	64(%rsp), %r8
	movq	%r8, 136(%rcx)
	movq	72(%rsp), %rax
	movq	%rax, 176(%rcx)
	movq	%rbp, 104(%rcx)
	movq	%rbx, 144(%rcx)
	movq	88(%rsp), %rax
	movq	%rax, 184(%rcx)
	movq	(%rsp), %rax
	movq	%rax, 112(%rcx)
	movq	%rsi, 152(%rcx)
	movq	24(%rsp), %rsi
	movq	%rsi, 192(%rcx)
	movq	%r15, 80(%rcx)
	movq	56(%rsp), %rax
	movq	%rax, 88(%rcx)
	movq	%rdx, 128(%rcx)
	movq	80(%rsp), %rax
	movq	%rax, 168(%rcx)
	movq	%r14, 120(%rcx)
	movq	%r9, 56(%rcx)
	movq	%r11, 64(%rcx)
	movq	112(%rsp), %rax
	movq	%rax, 72(%rcx)
	addq	$224, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end5:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f, .Lfunc_end5-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash,"ax",@progbits
	.p2align	4
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash:
.Lfunc_begin6:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	subq	$352, %rsp
	.cfi_def_cfa_offset 384
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %rbx
	movq	%rdi, %r14
	leaq	8(%rsp), %r15
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$124, %edx
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	addq	$352, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end6:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash, .Lfunc_end6-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize,"ax",@progbits
	.p2align	4
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize:
.Lfunc_begin7:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rsi, %rbx
	movq	336(%rsi), %rax
	cmpq	$135, %rax
	movl	$135, %r15d
	cmovbq	%rax, %r15
	movq	%rdi, %r14
	leaq	(%rsi,%r15), %rdi
	addq	$200, %rdi
	movl	$136, %edx
	subq	%r15, %rdx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	xorb	$1, 200(%rbx,%r15)
	xorb	$-128, 335(%rbx)
	movq	200(%rbx), %rax
	movq	208(%rbx), %rcx
	xorq	%rax, (%rbx)
	xorq	%rcx, 8(%rbx)
	movq	216(%rbx), %rax
	xorq	%rax, 16(%rbx)
	movq	224(%rbx), %rax
	xorq	%rax, 24(%rbx)
	movq	232(%rbx), %rax
	xorq	%rax, 32(%rbx)
	movq	240(%rbx), %rax
	xorq	%rax, 40(%rbx)
	movq	248(%rbx), %rax
	xorq	%rax, 48(%rbx)
	movq	256(%rbx), %rax
	xorq	%rax, 56(%rbx)
	movq	264(%rbx), %rax
	xorq	%rax, 64(%rbx)
	movq	272(%rbx), %rax
	xorq	%rax, 72(%rbx)
	movq	280(%rbx), %rax
	xorq	%rax, 80(%rbx)
	movq	288(%rbx), %rax
	xorq	%rax, 88(%rbx)
	movq	296(%rbx), %rax
	xorq	%rax, 96(%rbx)
	movq	304(%rbx), %rax
	xorq	%rax, 104(%rbx)
	movq	312(%rbx), %rax
	xorq	%rax, 112(%rbx)
	movq	320(%rbx), %rax
	xorq	%rax, 120(%rbx)
	movq	328(%rbx), %rax
	xorq	%rax, 128(%rbx)
	movq	%rbx, %rdi
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	movq	24(%rbx), %rax
	movq	%rax, 24(%r14)
	movq	16(%rbx), %rax
	movq	%rax, 16(%r14)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rcx, 8(%r14)
	movq	%rax, (%r14)
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end7:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize, .Lfunc_end7-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes,"ax",@progbits
	.p2align	4
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes:
.Lfunc_begin8:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$2776, %rsp
	.cfi_def_cfa_offset 2832
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, 192(%rsp)
	movl	(%rcx), %ebp
	leaq	20(%rsi), %rax
	movq	%rax, 1168(%rsp)
	movl	20(%rcx), %eax
	movl	%eax, 560(%rsp)
	movq	4(%rcx), %rax
	movq	%rcx, 104(%rsp)
	movq	12(%rcx), %rcx
	movq	%rcx, 552(%rsp)
	movq	%rax, 544(%rsp)
	movq	(%rsi), %rax
	movq	8(%rsi), %rcx
	movq	%rax, 564(%rsp)
	movq	%rcx, 572(%rsp)
	movl	16(%rsi), %eax
	movl	%eax, 580(%rsp)
	movq	20(%rsi), %rax
	movq	28(%rsi), %rcx
	movq	%rcx, 592(%rsp)
	movq	%rax, 584(%rsp)
	movq	%rsi, 128(%rsp)
	movl	36(%rsi), %eax
	movl	%eax, 600(%rsp)
	movabsq	$5573325903463453184, %rax
	movq	%rax, 604(%rsp)
	movabsq	$8515515479739749203, %rax
	movq	%rax, 612(%rsp)
	movl	$49, 620(%rsp)
	movq	32(%rdx), %rax
	movq	%rax, 656(%rsp)
	movq	24(%rdx), %rax
	movq	%rax, 648(%rsp)
	movq	16(%rdx), %rax
	movq	%rax, 640(%rsp)
	movq	(%rdx), %rax
	movq	8(%rdx), %rcx
	movq	%rcx, 632(%rsp)
	movq	%rax, 624(%rsp)
	leaq	200(%rsp), %rbx
	leaq	544(%rsp), %rsi
	movl	$120, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movl	%ebp, 88(%rsp)
	movl	%ebp, 320(%rsp)
	leaq	160(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar4hash
	xorl	%edx, %edx
	xorl	%esi, %esi
	.p2align	4
.LBB8_1:
	movq	%rsi, %rax
	shrq	$2, %rax
	movzbl	160(%rsp,%rax), %edi
	movl	%edx, %eax
	andb	$4, %al
	movl	%eax, %ecx
	xorb	$6, %cl
	movl	%edi, %r8d
	shrb	%cl, %r8b
	andb	$3, %r8b
	movb	%r8b, 200(%rsp,%rsi)
	xorb	$4, %al
	movl	%eax, %ecx
	shrb	%cl, %dil
	andb	$3, %dil
	movb	%dil, 201(%rsp,%rsi)
	addq	$2, %rsi
	addb	$4, %dl
	cmpq	$80, %rsi
	jne	.LBB8_1
	movzbl	200(%rsp), %eax
	movzbl	201(%rsp), %ecx
	movzbl	202(%rsp), %edx
	movzbl	203(%rsp), %esi
	movzbl	204(%rsp), %edi
	movzbl	205(%rsp), %r8d
	movzbl	206(%rsp), %r9d
	movzbl	207(%rsp), %r10d
	movzbl	208(%rsp), %r11d
	movzbl	209(%rsp), %ebx
	movzbl	210(%rsp), %r14d
	movzbl	211(%rsp), %r15d
	movzbl	212(%rsp), %r12d
	movq	%rax, 96(%rsp)
	movq	%rcx, 120(%rsp)
	addq	%rcx, %rax
	movq	%rdx, 112(%rsp)
	movq	%rsi, 1160(%rsp)
	leaq	(%rdx,%rsi), %rcx
	addq	%rax, %rcx
	movq	%rdi, 1152(%rsp)
	movq	%r8, 1144(%rsp)
	leaq	(%rdi,%r8), %rax
	movq	%r9, 1136(%rsp)
	addq	%r9, %rax
	addq	%rcx, %rax
	movq	%r10, 1128(%rsp)
	movq	%r11, 1120(%rsp)
	leaq	(%r10,%r11), %rcx
	movq	%rbx, 1112(%rsp)
	addq	%rbx, %rcx
	movq	%r14, 1104(%rsp)
	addq	%r14, %rcx
	addq	%rax, %rcx
	movzbl	213(%rsp), %edx
	movq	%r15, 1096(%rsp)
	movq	%r12, 1088(%rsp)
	leaq	(%r15,%r12), %rax
	movq	%rdx, 1080(%rsp)
	addq	%rdx, %rax
	movzbl	214(%rsp), %edx
	movq	%rdx, 1072(%rsp)
	addq	%rdx, %rax
	movzbl	215(%rsp), %edx
	movq	%rdx, 1064(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	216(%rsp), %ecx
	movzbl	217(%rsp), %edx
	movzbl	218(%rsp), %esi
	movq	%rcx, 1056(%rsp)
	movq	%rdx, 1048(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 1040(%rsp)
	addq	%rsi, %rcx
	movzbl	219(%rsp), %edx
	movq	%rdx, 1032(%rsp)
	addq	%rdx, %rcx
	movzbl	220(%rsp), %edx
	movq	%rdx, 1024(%rsp)
	addq	%rdx, %rcx
	movzbl	221(%rsp), %edx
	movq	%rdx, 1016(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	222(%rsp), %eax
	movzbl	223(%rsp), %edx
	movzbl	224(%rsp), %esi
	movq	%rax, 1008(%rsp)
	movq	%rdx, 1000(%rsp)
	addq	%rdx, %rax
	movq	%rsi, 992(%rsp)
	addq	%rsi, %rax
	movzbl	225(%rsp), %edx
	movq	%rdx, 984(%rsp)
	addq	%rdx, %rax
	movzbl	226(%rsp), %edx
	movq	%rdx, 976(%rsp)
	addq	%rdx, %rax
	movzbl	227(%rsp), %edx
	movq	%rdx, 968(%rsp)
	addq	%rdx, %rax
	movzbl	228(%rsp), %edx
	movq	%rdx, 960(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	229(%rsp), %ecx
	movzbl	230(%rsp), %edx
	movzbl	231(%rsp), %esi
	movq	%rcx, 952(%rsp)
	movq	%rdx, 944(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 936(%rsp)
	addq	%rsi, %rcx
	movzbl	232(%rsp), %edx
	movq	%rdx, 928(%rsp)
	addq	%rdx, %rcx
	movzbl	233(%rsp), %edx
	movq	%rdx, 920(%rsp)
	addq	%rdx, %rcx
	movzbl	234(%rsp), %edx
	movq	%rdx, 912(%rsp)
	addq	%rdx, %rcx
	movzbl	235(%rsp), %edx
	movq	%rdx, 904(%rsp)
	addq	%rdx, %rcx
	movzbl	236(%rsp), %edx
	movq	%rdx, 896(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	237(%rsp), %eax
	movzbl	238(%rsp), %edx
	movzbl	239(%rsp), %esi
	movq	%rax, 888(%rsp)
	movq	%rdx, 880(%rsp)
	addq	%rdx, %rax
	movq	%rsi, 872(%rsp)
	addq	%rsi, %rax
	movzbl	240(%rsp), %edx
	movq	%rdx, 864(%rsp)
	addq	%rdx, %rax
	movzbl	241(%rsp), %edx
	movq	%rdx, 856(%rsp)
	addq	%rdx, %rax
	movzbl	242(%rsp), %edx
	movq	%rdx, 848(%rsp)
	addq	%rdx, %rax
	movzbl	243(%rsp), %edx
	movq	%rdx, 840(%rsp)
	addq	%rdx, %rax
	movzbl	244(%rsp), %edx
	movq	%rdx, 832(%rsp)
	addq	%rdx, %rax
	movzbl	245(%rsp), %edx
	movq	%rdx, 824(%rsp)
	addq	%rdx, %rax
	addq	%rcx, %rax
	movzbl	246(%rsp), %ecx
	movzbl	247(%rsp), %edx
	movzbl	248(%rsp), %esi
	movq	%rcx, 816(%rsp)
	movq	%rdx, 808(%rsp)
	addq	%rdx, %rcx
	movq	%rsi, 800(%rsp)
	addq	%rsi, %rcx
	movzbl	249(%rsp), %edx
	movq	%rdx, 792(%rsp)
	addq	%rdx, %rcx
	movzbl	250(%rsp), %edx
	movq	%rdx, 784(%rsp)
	addq	%rdx, %rcx
	movzbl	251(%rsp), %edx
	movq	%rdx, 776(%rsp)
	addq	%rdx, %rcx
	movzbl	252(%rsp), %edx
	movq	%rdx, 768(%rsp)
	addq	%rdx, %rcx
	movzbl	253(%rsp), %edx
	movq	%rdx, 760(%rsp)
	addq	%rdx, %rcx
	movzbl	254(%rsp), %edx
	movq	%rdx, 752(%rsp)
	addq	%rdx, %rcx
	movzbl	255(%rsp), %edx
	movq	%rdx, 744(%rsp)
	addq	%rdx, %rcx
	addq	%rax, %rcx
	movzbl	256(%rsp), %eax
	movzbl	257(%rsp), %edx
	movzbl	258(%rsp), %esi
	movq	%rax, 736(%rsp)
	movq	%rdx, 728(%rsp)
	addq	%rdx, %rax
	movq	%rsi, 720(%rsp)
	addq	%rsi, %rax
	movzbl	259(%rsp), %edx
	movq	%rdx, 712(%rsp)
	addq	%rdx, %rax
	movzbl	260(%rsp), %edx
	movq	%rdx, 704(%rsp)
	addq	%rdx, %rax
	movzbl	261(%rsp), %edx
	movq	%rdx, 696(%rsp)
	addq	%rdx, %rax
	movzbl	262(%rsp), %edx
	movq	%rdx, 688(%rsp)
	addq	%rdx, %rax
	movzbl	263(%rsp), %edx
	movq	%rdx, 680(%rsp)
	addq	%rdx, %rax
	movzbl	264(%rsp), %edx
	movq	%rdx, 672(%rsp)
	addq	%rdx, %rax
	movzbl	265(%rsp), %edx
	movq	%rdx, 664(%rsp)
	addq	%rdx, %rax
	movzbl	266(%rsp), %r13d
	addq	%r13, %rax
	addq	%rcx, %rax
	movzbl	267(%rsp), %ebp
	movzbl	268(%rsp), %ecx
	movzbl	269(%rsp), %edx
	leaq	(%rcx,%rbp), %r15
	addq	%rdx, %r15
	movzbl	270(%rsp), %esi
	addq	%rsi, %r15
	movzbl	271(%rsp), %edi
	addq	%rdi, %r15
	movzbl	272(%rsp), %r12d
	addq	%r12, %r15
	movzbl	273(%rsp), %r8d
	addq	%r8, %r15
	movzbl	274(%rsp), %r9d
	addq	%r9, %r15
	movzbl	275(%rsp), %r10d
	addq	%r10, %r15
	movzbl	276(%rsp), %r11d
	addq	%r11, %r15
	movzbl	277(%rsp), %ebx
	addq	%rbx, %r15
	movzbl	278(%rsp), %r14d
	addq	%r14, %r15
	addq	%rax, %r15
	movl	88(%rsp), %eax
	bswapl	%eax
	movl	%eax, 92(%rsp)
	movzbl	279(%rsp), %eax
	addq	%rax, %r15
	cmpq	$160, %r15
	jne	.LBB8_11
	movq	96(%rsp), %r15
	movb	%r15b, 8(%rsp)
	movq	120(%rsp), %r15
	movb	%r15b, 9(%rsp)
	movq	112(%rsp), %r15
	movb	%r15b, 10(%rsp)
	movq	1160(%rsp), %r15
	movb	%r15b, 11(%rsp)
	movq	1152(%rsp), %r15
	movb	%r15b, 12(%rsp)
	movq	1144(%rsp), %r15
	movb	%r15b, 13(%rsp)
	movq	1136(%rsp), %r15
	movb	%r15b, 14(%rsp)
	movq	1128(%rsp), %r15
	movb	%r15b, 15(%rsp)
	movq	1120(%rsp), %r15
	movb	%r15b, 16(%rsp)
	movq	1112(%rsp), %r15
	movb	%r15b, 17(%rsp)
	movq	1104(%rsp), %r15
	movb	%r15b, 18(%rsp)
	movq	1096(%rsp), %r15
	movb	%r15b, 19(%rsp)
	movq	1088(%rsp), %r15
	movb	%r15b, 20(%rsp)
	movq	1080(%rsp), %r15
	movb	%r15b, 21(%rsp)
	movq	1072(%rsp), %r15
	movb	%r15b, 22(%rsp)
	movq	1064(%rsp), %r15
	movb	%r15b, 23(%rsp)
	movq	1056(%rsp), %r15
	movb	%r15b, 24(%rsp)
	movq	1048(%rsp), %r15
	movb	%r15b, 25(%rsp)
	movq	1040(%rsp), %r15
	movb	%r15b, 26(%rsp)
	movq	1032(%rsp), %r15
	movb	%r15b, 27(%rsp)
	movq	1024(%rsp), %r15
	movb	%r15b, 28(%rsp)
	movq	1016(%rsp), %r15
	movb	%r15b, 29(%rsp)
	movq	1008(%rsp), %r15
	movb	%r15b, 30(%rsp)
	movq	1000(%rsp), %r15
	movb	%r15b, 31(%rsp)
	movq	992(%rsp), %r15
	movb	%r15b, 32(%rsp)
	movq	984(%rsp), %r15
	movb	%r15b, 33(%rsp)
	movq	976(%rsp), %r15
	movb	%r15b, 34(%rsp)
	movq	968(%rsp), %r15
	movb	%r15b, 35(%rsp)
	movq	960(%rsp), %r15
	movb	%r15b, 36(%rsp)
	movq	952(%rsp), %r15
	movb	%r15b, 37(%rsp)
	movq	944(%rsp), %r15
	movb	%r15b, 38(%rsp)
	movq	936(%rsp), %r15
	movb	%r15b, 39(%rsp)
	movq	928(%rsp), %r15
	movb	%r15b, 40(%rsp)
	movq	920(%rsp), %r15
	movb	%r15b, 41(%rsp)
	movq	912(%rsp), %r15
	movb	%r15b, 42(%rsp)
	movq	904(%rsp), %r15
	movb	%r15b, 43(%rsp)
	movq	896(%rsp), %r15
	movb	%r15b, 44(%rsp)
	movq	888(%rsp), %r15
	movb	%r15b, 45(%rsp)
	movq	880(%rsp), %r15
	movb	%r15b, 46(%rsp)
	movq	872(%rsp), %r15
	movb	%r15b, 47(%rsp)
	movq	864(%rsp), %r15
	movb	%r15b, 48(%rsp)
	movq	856(%rsp), %r15
	movb	%r15b, 49(%rsp)
	movq	848(%rsp), %r15
	movb	%r15b, 50(%rsp)
	movq	840(%rsp), %r15
	movb	%r15b, 51(%rsp)
	movq	832(%rsp), %r15
	movb	%r15b, 52(%rsp)
	movq	824(%rsp), %r15
	movb	%r15b, 53(%rsp)
	movq	816(%rsp), %r15
	movb	%r15b, 54(%rsp)
	movq	808(%rsp), %r15
	movb	%r15b, 55(%rsp)
	movq	800(%rsp), %r15
	movb	%r15b, 56(%rsp)
	movq	792(%rsp), %r15
	movb	%r15b, 57(%rsp)
	movq	784(%rsp), %r15
	movb	%r15b, 58(%rsp)
	movq	776(%rsp), %r15
	movb	%r15b, 59(%rsp)
	movq	768(%rsp), %r15
	movb	%r15b, 60(%rsp)
	movq	760(%rsp), %r15
	movb	%r15b, 61(%rsp)
	movq	752(%rsp), %r15
	movb	%r15b, 62(%rsp)
	movq	744(%rsp), %r15
	movb	%r15b, 63(%rsp)
	movq	736(%rsp), %r15
	movb	%r15b, 64(%rsp)
	movq	728(%rsp), %r15
	movb	%r15b, 65(%rsp)
	movq	720(%rsp), %r15
	movb	%r15b, 66(%rsp)
	movq	712(%rsp), %r15
	movb	%r15b, 67(%rsp)
	movq	704(%rsp), %r15
	movb	%r15b, 68(%rsp)
	movq	696(%rsp), %r15
	movb	%r15b, 69(%rsp)
	movq	688(%rsp), %r15
	movb	%r15b, 70(%rsp)
	movq	680(%rsp), %r15
	movb	%r15b, 71(%rsp)
	movq	672(%rsp), %r15
	movb	%r15b, 72(%rsp)
	movq	664(%rsp), %r15
	movb	%r15b, 73(%rsp)
	movb	%r13b, 74(%rsp)
	movb	%bpl, 75(%rsp)
	movb	%cl, 76(%rsp)
	movb	%dl, 77(%rsp)
	movb	%sil, 78(%rsp)
	movb	%dil, 79(%rsp)
	movb	%r12b, 80(%rsp)
	movb	%r8b, 81(%rsp)
	movq	104(%rsp), %rcx
	leaq	24(%rcx), %rdx
	movq	%rdx, 112(%rsp)
	addq	$1624, %rcx
	movq	%rcx, 104(%rsp)
	movb	%r9b, 82(%rsp)
	movb	%r10b, 83(%rsp)
	movb	%r11b, 84(%rsp)
	movb	%bl, 85(%rsp)
	movb	%r14b, 86(%rsp)
	movb	%al, 87(%rsp)
	xorl	%eax, %eax
	leaq	200(%rsp), %rbx
	movq	memset@GOTPCREL(%rip), %r15
	movq	128(%rsp), %r14
	movl	88(%rsp), %ebp
	jmp	.LBB8_4
	.p2align	4
.LBB8_7:
	movl	152(%rsp), %eax
	movl	%eax, 216(%rsp)
	movq	136(%rsp), %rcx
	movq	144(%rsp), %rdx
	movq	%rdx, 208(%rsp)
	movq	120(%rsp), %rsi
	movq	%rcx, 1176(%rsp,%rsi,4)
	movl	%eax, 1192(%rsp,%rsi,4)
	movq	%rdx, 1184(%rsp,%rsi,4)
	movq	96(%rsp), %rax
	incq	%rax
	cmpq	$80, %rax
	je	.LBB8_8
.LBB8_4:
	movzbl	8(%rsp,%rax), %r12d
	movq	%rax, 96(%rsp)
	leaq	(%rax,%rax,4), %rsi
	movq	112(%rsp), %rdx
	movq	(%rdx,%rsi,4), %rax
	movq	8(%rdx,%rsi,4), %rcx
	movq	%rax, 136(%rsp)
	movq	%rcx, 144(%rsp)
	movq	%rsi, 120(%rsp)
	movl	16(%rdx,%rsi,4), %eax
	movl	%eax, 152(%rsp)
	cmpq	$2, %r12
	ja	.LBB8_7
	movq	96(%rsp), %rax
	movl	%eax, %r13d
	shll	$24, %r13d
	shll	$24, %r12d
	.p2align	4
.LBB8_6:
	movw	$0, 168(%rsp)
	movq	$0, 160(%rsp)
	movl	%ebp, 170(%rsp)
	movl	%r13d, 174(%rsp)
	movl	%r12d, 178(%rsp)
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*%r15
	movl	$20, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbx, %rdi
	leaq	160(%rsp), %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	movl	$20, %edx
	movq	%rbx, %rdi
	leaq	136(%rsp), %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	leaq	544(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	movq	544(%rsp), %rax
	movq	552(%rsp), %rcx
	movq	%rax, 136(%rsp)
	movq	%rcx, 144(%rsp)
	movl	560(%rsp), %eax
	movl	%eax, 152(%rsp)
	addq	$16777216, %r12
	cmpq	$50331648, %r12
	jne	.LBB8_6
	jmp	.LBB8_7
.LBB8_8:
	movq	$0, 544(%rsp)
	movw	$256, 552(%rsp)
	movl	88(%rsp), %eax
	movl	%eax, 554(%rsp)
	movq	$0, 558(%rsp)
	leaq	200(%rsp), %r15
	xorl	%r14d, %r14d
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$20, %edx
	movq	%r15, %rdi
	movq	128(%rsp), %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	leaq	544(%rsp), %rsi
	movl	$22, %edx
	movq	%r15, %rdi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	leaq	1176(%rsp), %rbx
	movl	$1600, %edx
	movq	%r15, %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	leaq	160(%rsp), %rdi
	movq	%r15, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	movl	$1, %r15d
	movl	92(%rsp), %ebp
	movq	104(%rsp), %r12
	.p2align	4
.LBB8_9:
	leaq	(%r12,%r14), %rax
	addq	$20, %r14
	testb	$1, %bpl
	movq	%rax, %rcx
	leaq	160(%rsp), %rdx
	cmoveq	%rdx, %rcx
	cmovneq	%rdx, %rax
	movl	16(%rcx), %edx
	movl	%edx, 216(%rsp)
	movq	(%rcx), %rdx
	movq	8(%rcx), %rcx
	movq	%rcx, 208(%rsp)
	movq	%rdx, 200(%rsp)
	movl	16(%rax), %ecx
	leaq	200(%rsp), %r13
	movl	%ecx, 36(%r13)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 28(%r13)
	movq	%rcx, 20(%r13)
	shrl	%ebp
	movq	$0, 8(%rsp)
	movw	$512, 16(%rsp)
	movl	%r15d, %eax
	bswapl	%eax
	movl	%ebp, %ecx
	bswapl	%ecx
	movl	$0, 18(%rsp)
	movl	%eax, 22(%rsp)
	movl	%ecx, 26(%rsp)
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$20, %edx
	movq	%rbx, %rdi
	movq	128(%rsp), %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	movl	$22, %edx
	movq	%rbx, %rdi
	leaq	8(%rsp), %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	movl	$40, %edx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	leaq	544(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher8finalize
	movq	544(%rsp), %rax
	movq	552(%rsp), %rcx
	movq	%rax, 160(%rsp)
	movq	%rcx, 168(%rsp)
	movl	560(%rsp), %eax
	movl	%eax, 176(%rsp)
	incl	%r15d
	cmpq	$640, %r14
	jne	.LBB8_9
	leaq	160(%rsp), %rdi
	movl	$20, %edx
	movq	1168(%rsp), %rsi
	callq	*memcmp@GOTPCREL(%rip)
	testl	%eax, %eax
	je	.LBB8_12
.LBB8_11:
	movq	192(%rsp), %rax
	movb	$6, (%rax)
	movl	92(%rsp), %ecx
	movl	%ecx, 4(%rax)
.LBB8_13:
	addq	$2776, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.LBB8_12:
	.cfi_def_cfa_offset 2832
	movq	192(%rsp), %rax
	movb	$-1, (%rax)
	jmp	.LBB8_13
.Lfunc_end8:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes, .Lfunc_end8-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf4xmss6verify12verify_bytes
	.cfi_endproc

	.type	.Lanon.590f69a993f0a44395864b73a406d149.2,@object
	.section	.rodata..Lanon.590f69a993f0a44395864b73a406d149.2,"a",@progbits
.Lanon.590f69a993f0a44395864b73a406d149.2:
	.asciz	"\000\022leanXMSS:160-v1\000\000"
	.size	.Lanon.590f69a993f0a44395864b73a406d149.2, 20

	.type	.Lanon.590f69a993f0a44395864b73a406d149.3,@object
	.section	.rodata..Lanon.590f69a993f0a44395864b73a406d149.3,"a",@progbits
	.p2align	3, 0x0
.Lanon.590f69a993f0a44395864b73a406d149.3:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.590f69a993f0a44395864b73a406d149.3, 192

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
