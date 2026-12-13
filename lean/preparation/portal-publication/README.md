# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Blattner’s Fold Classification of Nilpotent Tridiagonal Matrices with Entries in Minus One, Zero and One

## Original statement

    Prove that $M$ is nilpotent if and only if, after cutting between positions $k$ and $k+1$ at every edge with $b_k=0$, the pair of each consecutive block is obtained from $((0),())$ by finitely many odd folds and admissible even folds. Within each block use the corresponding entries of $d$ and the internal products $b_k$. With no zero products the criterion applies to the whole matrix as one block.
    
    Prove that $\mathcal{N}_1=\{((0),())\}$ and that for every $h\ge 1$,
    $$
    \mathcal{N}_{2h+1}=\{\Phi_\varepsilon(p)\mid p\in\mathcal{N}_h,\ \varepsilon\in\{-1,1\}\},
    $$
    $$
    \mathcal{N}_{2h}=\{\Psi_\delta(p)\mid p=(d,b)\in\mathcal{N}_h,\ d_h=0,\ \delta\in\{-1,1\}\}.
    $$
    In each equality, the output pair uniquely determines its smaller pair and the sign of the fold.

## Source or original work

    Marcel Blattner (2026), Nilpotent tridiagonal matrices with entries restricted to minus one, zero and one. arXiv first version, Section 1.1 on pages 1–3, with the proof in Section 3.2.

## Definitions and assumptions

    Let $n\ge 1$. Let $M$ be the integer tridiagonal matrix with diagonal $d=(d_1,\ldots,d_n)$, superdiagonal $a=(a_1,\ldots,a_{n-1})$ and subdiagonal $c=(c_1,\ldots,c_{n-1})$. All entries of $d,a,c$ belong to $\{-1,0,1\}$. Put $b_k=a_kc_k$.
    
    A pair $p=(d,b)$ of size $h\ge 1$ with $d\in\{-1,0,1\}^h$ and $b\in\{-1,1\}^{h-1}$ satisfies $p\in\mathcal{N}_h$ if and only if the tridiagonal matrix with diagonal $d$, superdiagonal all ones and subdiagonal $b$ is nilpotent. Let $\Vert$ denote concatenation of sequences and $\operatorname{rev}$ denote reversal. For signs $\varepsilon,\delta\in\{-1,1\}$, define the odd fold by
    $$
    \Phi_\varepsilon(d,b)=\bigl(d\Vert(0)\Vert\operatorname{rev}d,\ b\Vert(\varepsilon,-\varepsilon)\Vert\operatorname{rev}b\bigr).
    $$
    Writing $d=u\Vert(t)$ with last entry $t$, define the even fold by
    $$
    \Psi_\delta(d,b)=\bigl(u\Vert(t-\delta,t+\delta)\Vert\operatorname{rev}u,\ b\Vert(-1)\Vert\operatorname{rev}b\bigr).
    $$
    An even fold is admissible for the construction when $t=0$.
