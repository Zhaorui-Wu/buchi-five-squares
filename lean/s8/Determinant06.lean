import Contraction06
import P.AbcPolynomialMethod.DerivativeIdealElimination.HnormHcomapEq
import P.AbcPolynomialMethod.DerivativeIdealElimination.AsSumSumMembership
import P.AbcPolynomialMethod.DerivativeIdealElimination.MvPolynomialMvPolynomial
import P.AbcPolynomialMethod.DerivativeIdealElimination.MvPolynomialPolynomial
import P.AbcPolynomialMethod.DerivativeIdealElimination.LeftNeZeroOfMulRightNeZeroOfMul

namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- Project 06, the elimination determinant, with the raw weighted low-row count. -/
theorem determinant : InfiniteMvPolynomialCondition_2 :=
  mvPolynomialPolynomial_6 mvPolynomialMvPolynomial asSumSumMembership
    leftNeZeroOfMulRightNeZeroOfMul_2
    (hnormHcomapEq cardinalMkLeTrdegMvPolynomial finiteDimensionalIffFg)

#print axioms determinant
end Arithmetic.WittCoordinateVanishing.Buchi06
