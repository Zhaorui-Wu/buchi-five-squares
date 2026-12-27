import ContactLower
import ContactCharts

open MvPolynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "W" => WittVector p (MvPolynomial XY k)

/-- The full list of doubly-low coefficients in the two-mark chart. -/
def pairLow (i j : Fin 5) : MvPolynomial XY k →ₗ[k] MvPolynomial XY k :=
  (keepBelow k (Finsupp.weight (Lattice.xWeight p)) (lowOrder p)).comp
    ((keepBelow k (Finsupp.weight (Lattice.yWeight p)) (lowOrder p)).comp
      (pairChange k p i j).toLinearMap)

theorem pairLow_coeff (i j : Fin 5) (f : MvPolynomial XY k) (a : XY →₀ ℕ) :
    (pairLow k p i j f).coeff a =
      if Finsupp.weight (Lattice.xWeight p) a < lowOrder p ∧
         Finsupp.weight (Lattice.yWeight p) a < lowOrder p
      then (pairChange k p i j f).coeff a else 0 := by
  simp only [pairLow, LinearMap.comp_apply, AlgHom.toLinearMap_apply, keepBelow_coeff]
  split_ifs <;> grind

omit [Fact p.Prime] in
theorem chart_preserve_low (a : Fin 2) (V : W) (w : XY → ℕ)
    (hw : ∀ z : XY, z.1.1 = a → w z = p^z.1.2)
    (g : MvPolynomial XY k) (hg : ∀ b ∈ g.support,
      lowOrder p ≤ Finsupp.weight (Lattice.xWeight p) b) :
    ∀ b ∈ (chartEval k p (planeWitt k p a) V g).support,
      lowOrder p ≤ Finsupp.weight w b := by
  refine lower_subst _ _ _ ?_ _ _ hg
  rintro ⟨⟨t,j⟩,hj⟩ b hb
  fin_cases t
  · let z : XY := ⟨(a,j),hj⟩
    have he : b = Finsupp.single z 1 := by
      erw [chart_eval_X] at hb
      change b ∈ ((planeWitt k p a).coeff j).support at hb
      erw [planeWitt, aevalIdentityIdentity (dep := depInProof 2 22) (l := a) hj,
        support_X, Finset.mem_singleton] at hb
      exact hb
    rw [he, Finsupp.weight_single, one_smul, hw z rfl]
    exact le_rfl
  · exact Nat.zero_le _

theorem pairLow_left [CharP k p] (_hp : 4 < p) (i j : Fin 5) (_hij : i ≠ j)
    (f : MvPolynomial XY k) (h : lowTest k p i f = 0) : pairLow k p i j f = 0 := by
  have hl := chart_preserve_low k p 0 (pairS k p i j) (Lattice.xWeight p)
    (fun z hz => by simp [Lattice.xWeight, hz, baseWeight]) _ ((lowTest_zero ..).mp h)
  ext a
  rw [pairLow_coeff, pairChange_left, AlgHom.comp_apply]
  split
  · next ha => exact notMem_support_iff.mp (fun hb => (not_le.mpr ha.1) (hl a hb))
  · simp

theorem pairLow_right [CharP k p] (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j)
    (f : MvPolynomial XY k) (h : lowTest k p j f = 0) : pairLow k p i j f = 0 := by
  have hl := chart_preserve_low k p 1 (pairS k p i j) (Lattice.yWeight p)
    (fun z hz => by simp [Lattice.yWeight, hz, baseWeight]) _ ((lowTest_zero ..).mp h)
  ext a
  rw [pairLow_coeff, pairChange_right k p hp i j hij, AlgHom.comp_apply]
  split
  · next ha => exact notMem_support_iff.mp (fun hb => (not_le.mpr ha.2) (hl a hb))
  · simp

end
end Buchi.S6
