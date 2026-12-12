# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wang’s Conjecture 3.26 on bounded relative Davenport constants in periodic semigroups

## Original statement

    Let $S$ be a commutative periodic semigroup and $R$ a commutative ring with identity. Write $\bar a$ for the image of $a$ in the quotient $S/\mathcal H$ by Green’s congruence. Does the following implication hold?
    
    $$
    d(S,R)<\infty \quad\Longrightarrow\quad \sup\bigl\{D_{\bar a}(S/\mathcal H) : a\in S,\ \langle a\rangle\text{ is not a group}\bigr\}<\infty.
    $$

## Source or original work

    Guoqing Wang, arXiv:2509.18724v1, §3, Conjecture 3.26, p. 23. [Conjecture 3.26](https://arxiv.org/html/2509.18724v1#S3.Thmtheorem26)

## Definitions and assumptions

    Periodicity means that each positive cyclic subsemigroup $\langle a\rangle=\{ma:m\ge 1\}$ is finite. When $\langle a\rangle$ is a group, its identity belongs to $\langle a\rangle$. Green’s congruence identifies $a,b\in S$ when their principal ideals $(a)=\{a\}\cup\{a+c:c\in S\}$ and $(b)$ are equal.
    
    Let $e(s)$ be the unique idempotent of $\langle s\rangle$. The constant $d(S,R)$ is the supremum of finite lengths $\ell$ for which some sequence $s_1,\ldots,s_\ell$ in $S$ satisfies
    
    $$
    \prod_{i=1}^{\ell}\bigl(X^{s_i}-c_i X^{e(s_i)}\bigr)\ne 0\quad\text{in } R[X;S]
    $$
    
    for every choice of nonzero coefficients $c_1,\ldots,c_\ell\in R$. Here $R[X;S]$ is the ordinary semigroup algebra with convolution. The relative Davenport constant $D_{\bar a}(S/\mathcal H)$ is the supremum of lengths of sequences in $S/\mathcal H$ with sum $\bar a$ and with no proper subsequence of the same sum. The empty subsequence sums to the identity when one exists.

## Source attribution

Authors: Guoqing Wang

Location: arXiv:2509.18724v1, §3, Conjecture 3.26, p. 23. The definitions occur in §2, pp. 4–5 and 7–9. The canonical-image notation is in Theorem 3.1, p. 10.

Guoqing Wang posed Conjecture 3.26 in the 2025 preprint. His Theorem 3.25 takes the relative bound as a hypothesis. TrureTuring’s cited Lean theorem refutes the conjecture using one infinite commutative periodic monoid over the rationals.

Previous manuscript commit: `d46710ca38aeb05a1ca906e5944d9553d8a63c9e`

## 中文题名

Wang 关于周期半群的相对达文波特常数一致有界性的猜想 3.26

## 中文题面

设 $S$ 为交换周期半群，$R$ 为含幺交换环。记 $\bar a$ 为 $a$ 在 Green 同余商 $S/\mathcal H$ 中的像。下列蕴含式是否成立？

$$
d(S,R)<\infty \quad\Longrightarrow\quad \sup\bigl\{D_{\bar a}(S/\mathcal H) : a\in S,\ \langle a\rangle\text{ 不是群}\bigr\}<\infty.
$$

## Mathematical value

Theorem 3.25 assumes a uniform bound on the relative Davenport constants at the specified Green quotient elements. Conjecture 3.26 asks whether finiteness of the algebraic Davenport constant forces that bound.

## 中文价值说明

定理 3.25 假设指定的 Green 商元素的相对达文波特常数一致有界。猜想 3.26 问代数达文波特常数有限是否足以推出这个一致上界。
