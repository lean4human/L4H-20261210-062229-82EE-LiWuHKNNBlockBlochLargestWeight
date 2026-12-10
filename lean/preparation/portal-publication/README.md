# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Li–Wu conjecture on the largest Bloch weight in the Hamada–Kane–Nakagawa–Natsume state

## Original statement

    Let $N=2m$ with $m\ge 1$ and label the sites of a spin-$1/2$ ring by $0,\dots,N-1$. Let $\Psi_N$ be the Hamada–Kane–Nakagawa–Natsume (HKNN) vector of Eq. (6). For every partition of the sites into pairs, form the tensor product of the singlets $[a,b]=|\uparrow_a\downarrow_b\rangle-|\downarrow_a\uparrow_b\rangle$ with $a<b$ in each pair. Sum these products with coefficient $+1$ for every partition.
    
    Write $|\sigma\rangle$ for the unit basis vector of a spin configuration $\sigma$, and let $T$ shift every spin one site forward cyclically. For $t\in\{0,\dots,N-1\}$ set
    $$B(\sigma,t)=\sum_{j=0}^{N-1}e^{2\pi i t j/N}T^j|\sigma\rangle.$$
    For a nonzero Bloch sum its weight is
    $$W(\sigma,t)=\frac{|\langle B(\sigma,t),\Psi_N\rangle|^2}{\|B(\sigma,t)\|^2\|\Psi_N\|^2}.$$
    
    Let $b$ be the configuration with down spins precisely at $0,\dots,m-1$. Prove the strict form of the conjecture by showing that $B(b,m)\ne 0$ and that every nonzero $B(\sigma,t)$ satisfies $W(\sigma,t)<W(b,m)$ unless $t=m$ and $\sigma$ is a cyclic translate of $b$. The index $t=m$ represents the paper’s momentum $-\pi$ modulo $2\pi$.

## Source or original work

    Zimeng Li and Ning Wu, Exact momentum-space analysis of small spin-1/2 J1–J2 rings, arXiv:2604.23149v1, 25 April 2026. DOI 10.48550/arXiv.2604.23149. Section IV.C, p. 12, right column, the final paragraph immediately after Eq. (47), beginning “Thus, we conjecture that this property holds for arbitrary even number N”.

## Definitions and assumptions

    $m$ is any positive integer. The ring is periodic. The competitors range over all spin configurations and all momentum indices with nonzero Bloch sum, including those with a shorter translation period. $\Psi_N$ is the explicit singlet-product sum of Eq. (6).
