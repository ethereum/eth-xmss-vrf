	.att_syntax
	.file	"vrf_verify_asm.332e743eb10de5c0-cgu.0"
	.section	.text.memcmp,"ax",@progbits
	.globl	memcmp
	.p2align	4
	.type	memcmp,@function
memcmp:
.Lfunc_begin0:
	.cfi_sections .debug_frame
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB0_5
	xorl	%ecx, %ecx
	.p2align	4
.LBB0_2:
	movzbl	(%rdi,%rcx), %eax
	movzbl	(%rsi,%rcx), %r8d
	cmpb	%r8b, %al
	jne	.LBB0_6
	incq	%rcx
	cmpq	%rcx, %rdx
	jne	.LBB0_2
.LBB0_5:
	xorl	%eax, %eax
	retq
.LBB0_6:
	subl	%r8d, %eax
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
	je	.LBB1_6
	movl	%edx, %ecx
	andl	$3, %ecx
	cmpq	$4, %rdx
	jae	.LBB1_7
	xorl	%edi, %edi
	jmp	.LBB1_4
.LBB1_7:
	andq	$-4, %rdx
	xorl	%edi, %edi
	.p2align	4
.LBB1_8:
	movzbl	(%rsi,%rdi), %r8d
	movb	%r8b, (%rax,%rdi)
	movzbl	1(%rsi,%rdi), %r8d
	movb	%r8b, 1(%rax,%rdi)
	movzbl	2(%rsi,%rdi), %r8d
	movb	%r8b, 2(%rax,%rdi)
	movzbl	3(%rsi,%rdi), %r8d
	movb	%r8b, 3(%rax,%rdi)
	addq	$4, %rdi
	cmpq	%rdi, %rdx
	jne	.LBB1_8
	testq	%rcx, %rcx
	je	.LBB1_6
.LBB1_4:
	leaq	(%rax,%rdi), %rdx
	addq	%rdi, %rsi
	xorl	%edi, %edi
	.p2align	4
.LBB1_5:
	movzbl	(%rsi,%rdi), %r8d
	movb	%r8b, (%rdx,%rdi)
	incq	%rdi
	cmpq	%rdi, %rcx
	jne	.LBB1_5
.LBB1_6:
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
	je	.LBB2_6
	movl	%edx, %ecx
	andl	$7, %ecx
	cmpq	$8, %rdx
	jae	.LBB2_7
	xorl	%edi, %edi
	jmp	.LBB2_4
.LBB2_7:
	andq	$-8, %rdx
	xorl	%edi, %edi
	.p2align	4
.LBB2_8:
	movb	%sil, (%rax,%rdi)
	movb	%sil, 1(%rax,%rdi)
	movb	%sil, 2(%rax,%rdi)
	movb	%sil, 3(%rax,%rdi)
	movb	%sil, 4(%rax,%rdi)
	movb	%sil, 5(%rax,%rdi)
	movb	%sil, 6(%rax,%rdi)
	movb	%sil, 7(%rax,%rdi)
	addq	$8, %rdi
	cmpq	%rdi, %rdx
	jne	.LBB2_8
	testq	%rcx, %rcx
	je	.LBB2_6
.LBB2_4:
	addq	%rax, %rdi
	xorl	%edx, %edx
	.p2align	4
.LBB2_5:
	movb	%sil, (%rdi,%rdx)
	incq	%rdx
	cmpq	%rdx, %rcx
	jne	.LBB2_5
.LBB2_6:
	retq
.Lfunc_end2:
	.size	memset, .Lfunc_end2-memset
	.cfi_endproc

	.section	.text.vrf_verify_unchecked,"ax",@progbits
	.globl	vrf_verify_unchecked
	.p2align	4
	.type	vrf_verify_unchecked,@function
vrf_verify_unchecked:
.Lfunc_begin3:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$1504, %rsp
	.cfi_def_cfa_offset 1552
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %r14
	movq	%rsi, %rbx
	movq	32(%rdi), %rax
	movq	%rax, 176(%rsp)
	movq	24(%rdi), %rax
	movq	%rax, 168(%rsp)
	movq	16(%rdi), %rax
	movq	%rax, 160(%rsp)
	movq	(%rdi), %rax
	movq	8(%rdi), %rcx
	movq	%rcx, 152(%rsp)
	movq	%rax, 144(%rsp)
	leaq	40(%rdx), %rsi
	leaq	184(%rsp), %rdi
	movl	$1280, %edx
	callq	*memcpy@GOTPCREL(%rip)
	leaq	1464(%rsp), %rax
	movq	(%r14), %rcx
	movq	8(%r14), %rdx
	movq	%rcx, 1464(%rsp)
	movq	%rdx, 1472(%rsp)
	movq	16(%r14), %rcx
	movq	%rcx, 1480(%rsp)
	movq	24(%r14), %rcx
	movq	%rcx, 1488(%rsp)
	movq	32(%r14), %rcx
	movq	%rcx, 1496(%rsp)
	movq	%rbx, 136(%rsp)
	leaq	.Lanon.e09cb65aa0841ced86bb218ba6e1725e.3(%rip), %rcx
	movq	%rcx, 48(%rsp)
	movq	$8, 56(%rsp)
	movq	%rax, 64(%rsp)
	movq	$40, 72(%rsp)
	leaq	136(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	$8, 88(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 8(%rsp)
	leaq	48(%rsp), %r14
	leaq	8(%rsp), %r15
	movl	$3, %esi
	movq	%r14, %rdi
	movq	%r15, %rdx
	callq	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256
	movq	40(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	32(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 104(%rsp)
	movq	%rax, 96(%rsp)
	xorl	%r12d, %r12d
	leaq	96(%rsp), %r13
	.p2align	4
.LBB3_1:
	leaq	(%rsp,%r12), %rax
	addq	$184, %rax
	addq	$40, %r12
	testb	$1, %bl
	movq	%rax, %rcx
	cmoveq	%r13, %rcx
	cmovneq	%r13, %rax
	shrq	%rbx
	movq	%rcx, 8(%rsp)
	movq	$40, 16(%rsp)
	movq	%rax, 24(%rsp)
	movq	$40, 32(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 64(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 48(%rsp)
	movl	$2, %esi
	movq	%r15, %rdi
	movq	%r14, %rdx
	callq	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256
	movq	80(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	72(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	64(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	48(%rsp), %rax
	movq	56(%rsp), %rcx
	movq	%rcx, 104(%rsp)
	movq	%rax, 96(%rsp)
	cmpq	$1280, %r12
	jne	.LBB3_1
	leaq	96(%rsp), %rdi
	leaq	144(%rsp), %rsi
	movl	$40, %edx
	callq	*memcmp@GOTPCREL(%rip)
	xorl	%ecx, %ecx
	testl	%eax, %eax
	sete	%cl
	movq	%rcx, %rax
	addq	$1504, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end3:
	.size	vrf_verify_unchecked, .Lfunc_end3-vrf_verify_unchecked
	.cfi_endproc

	.section	.text.vrf_verify,"ax",@progbits
	.globl	vrf_verify
	.p2align	4
	.type	vrf_verify,@function
vrf_verify:
.Lfunc_begin4:
	.cfi_startproc
	movl	$3, %eax
	testq	%rsi, %rsi
	je	.LBB4_3
	testq	%rdi, %rdi
	je	.LBB4_2
	cmpq	$40, %rsi
	jne	.LBB4_3
	movl	$5, %eax
	testq	%r8, %r8
	je	.LBB4_3
	testq	%rcx, %rcx
	je	.LBB4_7
	cmpq	$1320, %r8
	jne	.LBB4_3
	pushq	%rax
	.cfi_def_cfa_offset 16
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	callq	*vrf_verify_unchecked@GOTPCREL(%rip)
	xorl	$1, %eax
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	retq
.LBB4_2:
	movl	$2, %eax
.LBB4_3:
	retq
.LBB4_7:
	movl	$4, %eax
	retq
.Lfunc_end4:
	.size	vrf_verify, .Lfunc_end4-vrf_verify
	.cfi_endproc

	.section	.text._RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256,"ax",@progbits
	.p2align	4
	.type	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256,@function
_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256:
.Lfunc_begin5:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$688, %rsp
	.cfi_def_cfa_offset 736
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, %r12
	shlq	$4, %r14
	addq	%rdi, %r14
	leaq	344(%rsp), %r15
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	.p2align	4
.LBB5_1:
	leaq	16(%r12), %r13
	movq	(%r12), %rsi
	movq	8(%r12), %rdx
	movq	%r15, %rdi
	callq	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update
	movq	%r13, %r12
	cmpq	%r14, %r13
	jne	.LBB5_1
	movq	%rsp, %r14
	leaq	344(%rsp), %rsi
	movl	$344, %edx
	movq	%r14, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movq	336(%rsp), %rax
	cmpq	$135, %rax
	movl	$135, %r15d
	cmovbq	%rax, %r15
	leaq	(%rsp,%r15), %rdi
	addq	$200, %rdi
	movl	$136, %edx
	subq	%r15, %rdx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	xorb	$31, 200(%rsp,%r15)
	xorb	$-128, 335(%rsp)
	movq	200(%rsp), %rax
	movq	208(%rsp), %rcx
	xorq	%rax, (%rsp)
	xorq	%rcx, 8(%rsp)
	movq	216(%rsp), %rax
	xorq	%rax, 16(%rsp)
	movq	224(%rsp), %rax
	xorq	%rax, 24(%rsp)
	movq	232(%rsp), %rax
	xorq	%rax, 32(%rsp)
	movq	240(%rsp), %rax
	xorq	%rax, 40(%rsp)
	movq	248(%rsp), %rax
	xorq	%rax, 48(%rsp)
	movq	256(%rsp), %rax
	xorq	%rax, 56(%rsp)
	movq	264(%rsp), %rax
	xorq	%rax, 64(%rsp)
	movq	272(%rsp), %rax
	xorq	%rax, 72(%rsp)
	movq	280(%rsp), %rax
	xorq	%rax, 80(%rsp)
	movq	288(%rsp), %rax
	xorq	%rax, 88(%rsp)
	movq	296(%rsp), %rax
	xorq	%rax, 96(%rsp)
	movq	304(%rsp), %rax
	xorq	%rax, 104(%rsp)
	movq	312(%rsp), %rax
	xorq	%rax, 112(%rsp)
	movq	320(%rsp), %rax
	xorq	%rax, 120(%rsp)
	movq	328(%rsp), %rax
	xorq	%rax, 128(%rsp)
	movq	%r14, %rdi
	callq	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f
	movq	(%rsp), %rax
	movq	%rax, (%rbx)
	movq	8(%rsp), %rax
	movq	%rax, 8(%rbx)
	movq	16(%rsp), %rax
	movq	%rax, 16(%rbx)
	movq	24(%rsp), %rax
	movq	%rax, 24(%rbx)
	movq	32(%rsp), %rax
	movq	%rax, 32(%rbx)
	addq	$688, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end5:
	.size	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256, .Lfunc_end5-_RNvNtCse80uYKbUGwC_12eth_xmss_vrf11keccak_hash8shake256
	.cfi_endproc

	.section	.text._RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update,"ax",@progbits
	.p2align	4
	.type	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update,@function
_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update:
.Lfunc_begin6:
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
	cmpq	$136, %rdi
	setae	%al
	testq	%rdx, %rdx
	sete	%cl
	orb	%al, %cl
	jne	.LBB6_8
	movq	%rdx, %rbx
	movq	%rsi, %r14
	xorl	%esi, %esi
	movq	memcpy@GOTPCREL(%rip), %rbp
	jmp	.LBB6_2
	.p2align	4
.LBB6_7:
	movq	%r13, %rsi
	cmpq	%rbx, %r13
	jae	.LBB6_8
.LBB6_2:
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
	je	.LBB6_4
	addq	%r12, %rdi
	movq	%rdi, 336(%r15)
	cmpq	$136, %rdi
	jb	.LBB6_7
	jmp	.LBB6_6
	.p2align	4
.LBB6_4:
	leaq	200(%r15), %rax
	addq	%rax, %rdi
	addq	%r14, %rsi
	movq	%r12, %rdx
	callq	*%rbp
	addq	336(%r15), %r12
	movq	%r12, %rdi
	movq	%rdi, 336(%r15)
	cmpq	$136, %rdi
	jb	.LBB6_7
.LBB6_6:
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
	callq	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f
	movq	$0, 336(%r15)
	xorl	%edi, %edi
	jmp	.LBB6_7
.LBB6_8:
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
.Lfunc_end6:
	.size	_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update, .Lfunc_end6-_RNvMNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalarNtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f,"ax",@progbits
	.p2align	4
	.type	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f,@function
_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f:
.Lfunc_begin7:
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
.LBB7_1:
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
	leaq	.Lanon.e09cb65aa0841ced86bb218ba6e1725e.4(%rip), %r8
	movq	16(%rsp), %rax
	xorq	(%rcx,%r8), %rax
	movq	24(%rsp), %rdi
	xorq	184(%rsp), %rdi
	movq	%rdi, 24(%rsp)
	xorq	136(%rsp), %rax
	movq	%rax, 16(%rsp)
	addq	$8, %rcx
	cmpq	$192, %rcx
	jne	.LBB7_1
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
.Lfunc_end7:
	.size	_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f, .Lfunc_end7-_RNvNtCse80uYKbUGwC_12eth_xmss_vrf13keccak_scalar8keccak_f
	.cfi_endproc

	.type	.Lanon.e09cb65aa0841ced86bb218ba6e1725e.3,@object
	.section	.rodata.cst8,"aM",@progbits,8
.Lanon.e09cb65aa0841ced86bb218ba6e1725e.3:
	.ascii	"VRF_LEAF"
	.size	.Lanon.e09cb65aa0841ced86bb218ba6e1725e.3, 8

	.type	.Lanon.e09cb65aa0841ced86bb218ba6e1725e.4,@object
	.section	.rodata..Lanon.e09cb65aa0841ced86bb218ba6e1725e.4,"a",@progbits
	.p2align	3, 0x0
.Lanon.e09cb65aa0841ced86bb218ba6e1725e.4:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.e09cb65aa0841ced86bb218ba6e1725e.4, 192

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
