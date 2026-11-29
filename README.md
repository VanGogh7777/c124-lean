# Finite-core operational equality and operator domination for C124

This project formalizes the conditional finite-core counterpart of Lemma 4 in Mark Gladden’s C124 v0.4, §3.4, p. 5, Eq. (34), and the complete output comparison following Eq. (35). Section 8, p. 10, identifies the Lean scope. Appendix B, p. 11, describes the Choi factorization and finite local unitary realization. [C124 v0.4](https://github.com/VanGogh7777/c124-lean/blob/1201781d01d75d8813a1c0995884119c65ce3f8b/paper/c124_manuscript_v0_4_finaldraft.pdf)

The operational results establish:

- Forward simulation of every original local protocol triple by a residual triple with the same full finite output matrix.
- Reverse simulation by lifting each residual controller through the fixed intertwining unital star-algebra map, with the same work space and product blank.
- Both inequalities and equality between the independently defined original and residual GHZ-fidelity suprema.

The model supplies the represented corner, base-range condition and three fixed bridges, including entry-range, spectator locality and intertwining. Each side has pairwise commuting local algebras, and the residual algebras are closed. The finite core densities are positive and trace one. The supremum theorem normalizes the positive continuous residual functional at the identity and permits singular functionals. The conformal-net construction, normality and infinite-core limits in the manuscript remain analytic.

`Challenge.lean` states the model and targets using Mathlib imports. `OperationalModel.lean` is the exact model prelude of the Challenge and supplies the fixed definitions to the Solution and preserved proof modules. The Challenge and Solution remain separately importable. Its literal evaluations use the same ordered Gram matrix and finite product functional as the preserved proof. `Solution.lean` applies the accepted theorems directly to those definitions. `Audit.lean` separately requests the axioms of the accepted and compared declarations. `SOURCE_BINDING.json` records the historical source and port hashes.

Mark Gladden authored the manuscript and directed the research. AI contributed to the accepted Lean proof and venue preparation. Van Luijk, Stottmeister and Wilming’s *Multipartite Embezzlement of Entanglement* gives the multipartite operational setting for the result. [Reference 3](https://doi.org/10.22331/q-2025-07-30-1818)

The arXiv category `quant-ph` reflects the local quantum extraction problem. MSC2020 `81P47` applies to the exact quantum-channel output comparison and GHZ-fidelity optimization.

The Lean code and included manuscript are licensed under [Apache-2.0](LICENSE). Mark Gladden is the responsible maintainer.

The same Comparator checks Eq. (37) in its two forms. A bounded positive operator on a finite sum of copies of a complete complex Hilbert space is dominated by the finite-core dimension times the block-diagonal lift of its actual diagonal-block sum. For a nonempty finite core, the normalized lift gives the dimension-squared coefficient.
