# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Winning parity self-conjugate partitions in CRIM (Conjecture 9)

## Original statement

    Conjecture 9 asserts that every parity self-conjugate partition $\lambda$ is a winning position in CRIM under normal play if and only if it is a stack of odd self-conjugate hooks and $[1]$.
    
    More explicitly, within the parity self-conjugate partitions,
    $$
    \lambda\in N\quad\Longleftrightarrow\quad
    \exists s\in\mathbb{Z}_{\ge 0},\ m_1,\ldots,m_s\ \text{positive odd integers},\quad
    \lambda=\Gamma_{m_1,m_1}\triangleleft\cdots\triangleleft\Gamma_{m_s,m_s}\triangleleft[1],
    $$
    where the stack must be defined. For $s=0$ the right-hand partition is $[1]$.
    
    The authors report verification for partitions of size at most 50.

## Source or original work

    Ina Bašić, Eric Gottlieb and Matjaž Krnc, CRIM: A Natural Game on Integer Partitions, arXiv:2606.16828v1 (15 June 2026). DOI 10.48550/arXiv.2606.16828. Section 5.1, Conjecture 9, printed and PDF page 20.

## Definitions and assumptions

    A partition $\lambda=[\lambda_1,\ldots,\lambda_r]$ has finitely many positive integer parts in weakly decreasing order. The empty partition is included. For comparisons at all positive indices, take missing parts to be zero. Its conjugate satisfies $\lambda'_j=\#\{i\mid 1\le i\le r,\ \lambda_i\ge j\}$. A partition is parity self-conjugate if
    $$
    \lambda_j\equiv\lambda'_j\pmod 2\qquad\text{for every }j\ge 1.
    $$
    
    In CRIM (Column-Row Impartial Merge), a move deletes any one row or column from the Young diagram and closes the gap. Column deletion is row deletion on the conjugate followed by conjugation. Under normal play, the player with no legal move loses. A position is in $N$ if the next player can guarantee a win.
    
    For a nonempty partition $\lambda$, its Durfee length $d=d(\lambda)$ is the greatest positive integer with $d\le\lambda_d$. Given a nonempty partition $\mu=[\mu_1,\ldots,\mu_k]$, the stack $\lambda\triangleleft\mu$ is defined when $d+k\le r$, $\lambda_{d+i}=d$ for every $1\le i\le k$, and $\lambda_d\ge d+\mu_1$. The resulting partition is
    $$
    [\lambda_1,\ldots,\lambda_d,\lambda_{d+1}+\mu_1,\ldots,\lambda_{d+k}+\mu_k,\lambda_{d+k+1},\ldots,\lambda_r].
    $$
    The source extends this associative operation to multiple partitions. A self-conjugate hook is $\Gamma_{m,m}=[m,1^{m-1}]$ with $m\ge 1$, where $1^{m-1}$ denotes $m-1$ copies of the part 1. An odd self-conjugate hook has odd $m$. The last factor is the one-cell partition.
