# Finite-core positive-operator domination

For a positive bounded operator (T) on the direct sum of (d) copies of a complete complex Hilbert space, the sum (S) of the actual diagonal blocks bounds (T) by (d) times the block-diagonal lift of (S). For (d>0), the equivalent normalized bound has coefficient (d^2). The residual Hilbert space may be infinite-dimensional.

The comparison covers the finite-core inequality used in C124 v0.4, §3.4, Eq. (37), p. 5, and described in §8, p. 10. It covers bounded positive operators and the actual block formulas. The paper's separate product-core protocol equality, trace-class and normality bridges, and continuum limits have separate evidence.

- `Challenge.lean` states both forms and fixes all the operator definitions using Mathlib imports alone.
- `Solution.lean` exposes the accepted declarations from the three-module proof library, ported to the repository's pinned compiler.
- `Audit.lean` records the axioms of the two theorems and the fixed interface.

The manuscript is by Mark Gladden. He designed and directed the AbPh research through EQP AI. AI systems contributed to the research and wrote the Lean proofs.

[C124 v0.4 manuscript](https://github.com/VanGogh7777/c124-lean/blob/1201781d01d75d8813a1c0995884119c65ce3f8b/paper/c124_manuscript_v0_4_finaldraft.pdf)

The Lean code and included manuscript are licensed under [Apache-2.0](LICENSE). Mark Gladden is the responsible maintainer.
