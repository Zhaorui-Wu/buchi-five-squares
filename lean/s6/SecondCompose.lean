import SecondMaps

open MvPolynomial WittVector
open scoped Ring
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory

namespace Buchi.S6
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "W" => WittVector p (MvPolynomial XY k)

theorem chart_square (U V : W) (i : Fin 5) :
    (chartEval k p U V).comp (squareChange k p i) =
      chartEval k p (U^2 - (i.val : W)*V - (i.val : W)^2) V := by
  let E := chartEval k p U V
  let Y := planeWitt k p 1
  let a : W := i.val
  let B : Fin 2 → W := ![planeWitt k p 0 ^ 2 - a*Y - a^2,Y]
  let C : Fin 2 → W := ![U^2 - a*V - a^2,V]
  have he (l : Fin 2) : truncate 22 (WittVector.map E.toRingHom (B l)) = truncate 22 (C l) := by
    have h₀ : truncate 22 (WittVector.map E.toRingHom (planeWitt k p 0)) =
        truncate 22 U := chart_on_plane k p U V 0
    have h₁ : truncate 22 (WittVector.map E.toRingHom Y) =
        truncate 22 V := chart_on_plane k p U V 1
    fin_cases l
    · change truncate 22 (WittVector.map E.toRingHom (planeWitt k p 0 ^ 2 - a*Y - a^2)) = _
      change _ = truncate 22 (U^2 - a*V - a^2)
      simp only [a, map_sub, map_mul, map_pow, map_natCast, h₀, h₁]
    · exact h₁
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply, chart_eval_X]
  change E (chartEval k p _ _ (X v)) = _
  rw [chart_eval_X]
  exact wittVectorIffCoeff.mp (he v.1.1) v.1.2 v.2

variable [CharP k p]

/-- Use M_j as the independent coordinate instead of V after M_i = G². -/
theorem secondChange_low (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) (V : W) :
    (secondChange k p i j V).comp (squareChange k p i) =
      (chartEval k p V (secondS k p i j V)).comp (lowChange k p j) := by
  have he : ((j.val : W) - (i.val : W)) * secondS k p i j V =
      V - planeWitt k p 0 ^ 2 - ((j.val : W)^2 - (i.val : W)^2) := by
    rw [secondS,← mul_assoc,pairSlope_mul k p hp i j hij,one_mul]
  rw [secondChange,chart_square,chart_low]
  apply congrArg (fun z => chartEval k p z (secondS k p i j V))
  linear_combination he

/-- The same double contact results if the j-th square is imposed first. -/
theorem secondChange_square (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) (B : W) :
    (secondChange k p i j (B^2)).comp (squareChange k p i) =
      (chartEval k p B (secondS k p i j (B^2))).comp (squareChange k p j) := by
  rw [secondChange_low k p hp i j hij,chart_low,chart_square]

#print axioms secondChange_low
#print axioms secondChange_square
end
end Buchi.S6
