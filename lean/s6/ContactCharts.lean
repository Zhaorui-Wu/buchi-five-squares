import ContactComposition

open MvPolynomial WittVector
open scoped Ring
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory

namespace Buchi.S6
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "W" => WittVector p (MvPolynomial XY k)

def chartEval (U V : W) : MvPolynomial XY k →ₐ[k] MvPolynomial XY k :=
  ev k (depInProof 2 22) ![U,V]

omit [Fact p.Prime] in
theorem chart_eval_X (U V : W) (v : XY) :
    chartEval k p U V (X v) = (![U,V] v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem chart_on_plane (U V : W) (a : Fin 2) :
    truncate 22 (WittVector.map (chartEval k p U V).toRingHom (planeWitt k p a)) =
      truncate 22 (![U,V] a) := by
  apply wittVectorIffCoeff.mpr
  intro j hj
  rw [map_coeff, planeWitt, aevalIdentityIdentity (dep := depInProof 2 22) (l := a) hj]
  exact chart_eval_X _ _ _ _ _

theorem chart_low (U V : W) (i : Fin 5) :
    (chartEval k p U V).comp (lowChange k p i) =
      chartEval k p (U - (i.val : W)*V - (i.val : W)^2) V := by
  let E := chartEval k p U V
  let Y := planeWitt k p 1
  let a : W := i.val
  let B : Fin 2 → W := ![planeWitt k p 0 - a*Y - a^2,Y]
  let C : Fin 2 → W := ![U - a*V - a^2,V]
  have he (l : Fin 2) : truncate 22 (WittVector.map E.toRingHom (B l)) = truncate 22 (C l) := by
    have h₀ : truncate 22 (WittVector.map E.toRingHom (planeWitt k p 0)) =
        truncate 22 U := chart_on_plane k p U V 0
    have h₁ : truncate 22 (WittVector.map E.toRingHom Y) =
        truncate 22 V := chart_on_plane k p U V 1
    fin_cases l
    · change truncate 22 (WittVector.map E.toRingHom (planeWitt k p 0 - a*Y - a^2)) = _
      change _ = truncate 22 (U - a*V - a^2)
      simp only [a, map_sub, map_mul, map_pow, map_natCast, h₀, h₁]
    · exact h₁
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply, chart_eval_X]
  change E (chartEval k p _ _ (X v)) = _
  rw [chart_eval_X]
  exact wittVectorIffCoeff.mp (he v.1.1) v.1.2 v.2

/-- S recovered from U=M_i and V'=M_j. Invert the constant in W(k)
before mapping it to the ring of slot polynomials. -/
def pairSlope (i j : Fin 5) : W :=
  WittVector.map MvPolynomial.C (((j.val : WittVector p k) - (i.val : WittVector p k))⁻¹ʳ)

def pairS (i j : Fin 5) : W :=
  pairSlope k p i j * (planeWitt k p 1 - planeWitt k p 0 -
    ((j.val : W)^2 - (i.val : W)^2))

def pairChange (i j : Fin 5) : MvPolynomial XY k →ₐ[k] MvPolynomial XY k :=
  let S := pairS k p i j
  chartEval k p (planeWitt k p 0 - (i.val : W)*S - (i.val : W)^2) S

theorem pairChange_left (i j : Fin 5) :
    pairChange k p i j =
      (chartEval k p (planeWitt k p 0) (pairS k p i j)).comp (lowChange k p i) :=
  (chart_low k p _ _ i).symm

omit [Fact p.Prime] in
private theorem inverse_formula {R : Type} [CommRing R] (U V a b S : R)
    (h : (b-a)*S = V - U - (b^2 - a^2)) :
    U-a*S-a^2 = V-b*S-b^2 := by linear_combination h

variable [CharP k p]

theorem pairSlope_mul (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) :
    ((j.val : W) - (i.val : W)) * pairSlope k p i j = 1 := by
  have h : IsUnit ((j.val : WittVector p k) - (i.val : WittVector p k)) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff ((j.val : WittVector p k) - (i.val : WittVector p k)) ≠ 0
    rw [map_sub, map_natCast, map_natCast, sub_ne_zero]
    exact fun h => hij (Fin.ext (CharP.natCast_injOn_Iio k p
      (show i.val < p by omega) (show j.val < p by omega) h.symm))
  have he := congrArg (WittVector.map (C : k →+* MvPolynomial XY k))
    (Ring.mul_inverse_cancel _ h)
  rw [map_mul, map_sub, map_natCast, map_natCast, map_one] at he
  exact he

theorem pairChange_right (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) :
    pairChange k p i j =
      (chartEval k p (planeWitt k p 1) (pairS k p i j)).comp (lowChange k p j) := by
  have hs : ((j.val : W) - (i.val : W)) * pairS k p i j =
      planeWitt k p 1 - planeWitt k p 0 - ((j.val : W)^2 - (i.val : W)^2) := by
    rw [pairS, ← mul_assoc, pairSlope_mul k p hp i j hij, one_mul]
  rw [chart_low]
  exact congrArg (fun A => chartEval k p A (pairS k p i j))
    (inverse_formula _ _ _ _ _ hs)

end
end Buchi.S6
