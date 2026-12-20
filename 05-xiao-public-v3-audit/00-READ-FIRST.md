# Public Xiao v3 audit: what must be repaired

**Text audited:** Stanley Yao Xiao, *Hilbert's tenth problem for systems of diagonal quadratic forms, and Büchi's problem*, [arXiv:2412.16740v3](https://arxiv.org/html/2412.16740v3). Equation labels and word indices below refer only to v3.

1. **Two coefficient swaps.** Deriving (6.41) from the original transfers or clearing denominators directly in (6.40) gives the seventh and eighth rows of (7.1) with β₁ and β₃ interchanged throughout those two rows. The cofactor used in Proposition 7.2 to force β₁=β₃ is identically zero after the correction. In fact, with the corrected rows the matrix has rank seven for the unequal choice as well. This is a failure of the stated implication, not a determination of which menus admit global integer lifts.
2. **A separate sign in (7.6).** Even with β₁=β₃, the final entry of one-based row eight is +γt₁₃ in the displayed row convention. Recomputing the two minors invoked for (8.2) gives the already-zero Type-I factor in both. They do not imply the new equalities in (8.2).
3. **The omitted term is explicit.** In the paper's word labels, the first expression asserted zero in (8.2) actually satisfies
   δ₁t₃t₁₂ − t₆t₉ = β₁β₂t₀t₁₅
   on the ordered positive original factor data. Here t₀=s₀s₃₁. The second corresponding defect is
   δ₁t₅t₁₀ − 4t₆t₉/(β₁β₂) = t₀t₁₅.
   See the full folded-product derivation and exact controls, not just an example with unequal parameters.

Read the independent matrix audit and corrected ten-transfer proof first, then the positive-defect and inverse note. The rational controls and local models test the implications; **they are not counterexamples over the integers**. The audit does not address an unpublished appendix or whether a different arithmetic proof succeeds. The separate height bound in this package does not rely on the audited argument.
