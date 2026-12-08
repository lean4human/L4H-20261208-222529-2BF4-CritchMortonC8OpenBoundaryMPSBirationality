# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Critch–Morton Conjecture 8 on three-site marginals of open-boundary matrix product states

## Original statement

    For each length $N$, take unrestricted $A_0,A_1\in\mathbb C^{2\times2}$ and independent $b_0,b_1\in\mathbb C^2$, and use the same $A_0,A_1$ at every site. The amplitudes are
    
    $$
    \psi_w=b_0^{\mathsf T}A_{w_1}\cdots A_{w_N}b_1,\qquad w\in\{0,1\}^N.
    $$
    
    Let $X_N=\overline{\mathrm{OB}}(2,2,N)\subseteq\mathbb C^{2^N}$ be the Zariski closure of the resulting amplitude tensors. For every integer $N\ge4$ and every integer $0\le a\le N-3$, let $m_{N,a}$ be the improper marginal to the consecutive sites $a+1,a+2,a+3$.
    
    $$
    (m_{N,a}\psi)_t=\sum_{u\in\{0,1\}^a}\sum_{v\in\{0,1\}^{N-a-3}}\psi_{utv},\qquad t\in\{0,1\}^3.
    $$
    
    Is each map $m_{N,a}\colon X_N\to X_3$ a birational equivalence?

## Source or original work

    Andrew Critch and Jason Morton, Algebraic Geometry of Matrix Product States, SIGMA 10 (2014), 095, DOI 10.3842/SIGMA.2014.095, arXiv:1210.2812v4, 10 September 2014. arXiv:1210.2812v4, §2, Conjecture 8, printed and PDF p. 6. Formula (2) and the definition of the model are on p. 5. The paragraph before Conjecture 8 defines the amplitude sum. The same conjecture appeared in v1 on 10 October 2012.

## Definitions and assumptions

    Work over $\mathbb C$ with affine Zariski closures. Here $a$ is the number of sites before the retained triple, so both end windows and every interior window are allowed. The superscript $\mathsf T$ denotes ordinary transpose. Every marginal entry is a sum of complex amplitudes over all exterior indices. The states are allowed arbitrary norm. Birationality means that for each $(N,a)$ the restriction of $m_{N,a}$ gives an isomorphism from the preimage of a nonempty principal open in $X_3$ onto that open, with a rational inverse whose coordinates have a common denominator on that open.
