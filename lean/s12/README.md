# Appendix: Xiao v3

[XiaoCheck](XiaoCheck.lean) is the entry point. All the appendix imports
use only Lean and Mathlib. The height bound does not import this appendix.

- [XiaoAtoms](XiaoAtoms.lean) reconstructs the lower atoms from the
  prescribed upper products and sixteen free positive rational values.
- [XiaoProduct](XiaoProduct.lean) and [XiaoInterpolation](XiaoInterpolation.lean)
  give the two moment equations. Counting factors directly gives a common
  multiplier, so the argument does not need fourth-root extraction.
  In the quartet omitting mark one the two swapped equations cannot
  both hold when the parameters differ.
- [XiaoMatrix](XiaoMatrix.lean), [XiaoRows](XiaoRows.lean),
  [XiaoRank](XiaoRank.lean), [XiaoPositive](XiaoPositive.lean) and
  [XiaoIntegral](XiaoIntegral.lean) handle the ten unknowns of Proposition
  7.2: rank seven, zero cofactors, and a strictly positive integer kernel
  vector under positive rational input. This last statement is about
  the linear system, not all the arithmetic conditions.
- [XiaoFour](XiaoFour.lean), [XiaoFactors](XiaoFactors.lean),
  [XiaoSingleton](XiaoSingleton.lean) and [XiaoLabels](XiaoLabels.lean)
  pass from five-mark factor data to rank four in the other, five-column
  system. [XiaoMinors](XiaoMinors.lean) proves the exact determinant
  identities and the non-cancellation issue in Proposition 7.4.
- [XiaoDefect](XiaoDefect.lean) and [XiaoWords](XiaoWords.lean) derive
  the missing products in (8.2) and show positivity over the rationals.

These calculations do not address later revisions or alternative arguments.
