# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Extremality of balanced beam-splitter states from finite Fock support

## Original statement

    Let $|\psi\rangle$ and $|\phi\rangle$ be any two normalized pure states of a single bosonic mode with finite Fock support. Mix them on a balanced beam splitter of transmissivity $1/2$ and discard the second output mode. Is the reduced state
    $$
    \sigma(\psi,\phi)=\operatorname{Tr}_2\!\left[
      U_{1/2}\bigl(|\psi\rangle\!\langle\psi|\otimes|\phi\rangle\!\langle\phi|\bigr)U_{1/2}^{\dagger}
    \right]
    $$
    an extreme point of the convex set of single-mode density operators whose Wigner functions are everywhere non-negative?

## Source or original work

    Extreme non-negative Wigner functions, arXiv:2512.14831v3, §6, printed and PDF p. 15.

## Definitions and assumptions

    The inputs may be arbitrary superpositions. Choose any common cutoff $N\in\mathbb N$ and take $\psi,\phi\in\mathbb C^{N+1}$ with $\sum_{n=0}^N|\psi_n|^2=\sum_{n=0}^N|\phi_n|^2=1$. The beam splitter preserves total photon number, so the reduced state is supported on levels $0,\ldots,2N$.
    
    On those levels a Wigner-positive state is a positive semidefinite matrix $A$ of trace one with $W_A(\alpha)\ge 0$ for every $\alpha\in\mathbb C$. The Wigner function is the linear combination of the Fock transition kernels of Eq. (48) with coefficients $A_{mn}$. Extremality means that if $\sigma=(X+Y)/2$ for two such states, then $X=Y=\sigma$. Positivity forces any endpoints of a decomposition of a state supported on levels $0,\ldots,2N$ to have that same support bound, so the finite matrix condition expresses extremality in the full set.
    
    The Lean amplitudes use the sign convention in which the input creation operators are mapped to $(a^\dagger+b^\dagger)/\sqrt{2}$ and $(-a^\dagger+b^\dagger)/\sqrt{2}$. Conjugating the two-mode rotation by parity on the second mode reverses its angle. Output parity disappears under the partial trace, and input parity permutes the normalized vectors at each cutoff, so the universal claim is independent of the angle convention.
