import ContactAffine

open MvPolynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory

namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "W" => WittVector p (MvPolynomial XY k)

theorem squareChange_zero :
    squareChange k p 0 = ev k (depInProof 2 22) ![planeWitt k p 0 ^ 2, planeWitt k p 1] := by
  simp [squareChange, markSubst]

/-- The universal vectors are truncated: composition is asserted on the
first 22 coordinates only. -/
private theorem map_plane (Z : Fin 2 → W) (i : Fin 2) :
    WittVector.truncate 22
      (WittVector.map (ev k (depInProof 2 22) Z).toRingHom (planeWitt k p i)) =
    WittVector.truncate 22 (Z i) := by
  apply wittVectorIffCoeff.mpr
  intro j hj
  rw [WittVector.map_coeff, planeWitt, aevalIdentityIdentity (dep := depInProof 2 22) (l := i) hj]
  exact aeval_X _ _

theorem squareChange_comp (i : Fin 5) (f : MvPolynomial XY k) :
    squareChange k p 0 (lowChange k p i f) = squareChange k p i f := by
  let E := squareChange k p 0
  let V := planeWitt k p 1
  let U := planeWitt k p 0
  let a : W := i.val
  let Y : Fin 2 → W := ![U - a * V - a^2, V]
  let Z : Fin 2 → W := ![U^2 - a * V - a^2, V]
  have he (l : Fin 2) :
      WittVector.truncate 22 (WittVector.map E.toRingHom (Y l)) =
        WittVector.truncate 22 (Z l) := by
    have h₀ : WittVector.truncate 22 (WittVector.map E.toRingHom U) =
        WittVector.truncate 22 (U^2) := by
      rw [show E = _ from squareChange_zero k p]
      exact map_plane k p _ 0
    have h₁ : WittVector.truncate 22 (WittVector.map E.toRingHom V) =
        WittVector.truncate 22 V := by
      rw [show E = _ from squareChange_zero k p]
      exact map_plane k p _ 1
    fin_cases l
    · change WittVector.truncate 22 (WittVector.map E.toRingHom (U - a * V - a^2)) = _
      change _ = WittVector.truncate 22 (U^2 - a * V - a^2)
      simp only [a, map_sub, map_mul, map_pow, map_natCast, h₀, h₁]
    · exact h₁
  have hc : E.comp (ev k (depInProof 2 22) Y) = ev k (depInProof 2 22) Z := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact wittVectorIffCoeff.mp (he v.1.1) v.1.2 v.2
  exact DFunLike.congr_fun hc f

end
end Buchi.S6
