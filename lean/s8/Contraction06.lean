import P.AbcPolynomialMethod.DerivativeIdealElimination.CardinalMkLeTrdegMvPolynomial
import P.AbcPolynomialMethod.DerivativeIdealElimination.FiniteDimensionalIffFg
import P.AbcPolynomialMethod.DerivativeIdealElimination.VarArithmeticHouse
import P.AbcPolynomialMethod.DerivativeIdealElimination.Slice

namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- Project 06, local contraction in detRem. The actual proofs are imported. -/
theorem contraction : PrimeIsAlgClosedCondition_6 :=
  primeOut (varArithmeticHouse cardinalMkLeTrdegMvPolynomial finiteDimensionalIffFg)

#print axioms contraction
end Arithmetic.WittCoordinateVanishing.Buchi06
