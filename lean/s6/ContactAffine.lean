import ContactMarks
import SlotBound
import Truncation
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open MvPolynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open Buchi.S10

namespace Buchi.S6
noncomputable section

variable {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime]
local notation "W" => WittVector p (MvPolynomial XY k)

/-- A fixed slope on an initial segment of the Witt coordinates. -/
private def Fits (w : XY → ℕ) (u : ℕ) (j : Fin 22) (v : W) :=
  ∀ i ≤ j.val, v.coeff i ∈ globalB k w (u*p^i)

variable {w : XY → ℕ} {u : ℕ} {j : Fin 22} {v t : WittVector p (MvPolynomial XY k)}

private theorem fits_add (hv : Fits w u j v) (ht : Fits w u j t) :
    Fits w u j (v+t) := by
  intro i hi
  exact shift_slot_bound_const p w v t ⟨i,hi.trans_lt j.isLt⟩ u
    (fun a ha => hv a (ha.trans hi)) (fun a ha => ht a (ha.trans hi))

private theorem fits_nmul (hv : Fits w u j v) (n : ℕ) : Fits w u j ((n : W)*v) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    intro i _
    rw [WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact fits_add ih hv

private theorem fits_one (w : XY → ℕ) (u : ℕ) (j : Fin 22) : Fits w u j (1 : W) := by
  intro i _
  by_cases h : i = 0
  · rw [h, WittVector.one_coeff_zero, global_mem_iff]
    simp
  · rw [WittVector.one_coeff_eq_of_pos p _ i (Nat.pos_of_ne_zero h)]
    exact Submodule.zero_mem _

private theorem fits_nat (w : XY → ℕ) (u : ℕ) (j : Fin 22) (n : ℕ) :
    Fits w u j (n : W) := by
  simpa only [mul_one] using fits_nmul (fits_one (k := k) (p := p) w u j) n

variable [CharP k p]

/-- Modulo the 22-slot truncation, negation equals a natural multiple. -/
private theorem fits_neg (hv : Fits w u j v) : Fits w u j (-v) := by
  let t := WittVector.truncate (p := p) (R := MvPolynomial XY k) 22
  have hz : (p : W).coeff 0 = 0 := by
    change WittVector.constantCoeff (p : W) = 0
    rw [map_natCast, CharP.cast_eq_zero]
  have ht : t ((p^22 : ℕ) : W) = 0 := by
    rw [Nat.cast_pow, map_pow]
    exact Buchi.Witt.base_nil (p : W) hz 22
  have he : t (((p^22-1 : ℕ) : W)*v) = t (-v) := by
    rw [map_neg, eq_neg_iff_add_eq_zero, ← map_add, ← add_one_mul]
    have h : ((p^22-1 : ℕ) : W) + 1 = ((p^22 : ℕ) : W) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pow_pos hp.out.pos)]
    rw [h, map_mul, ht, zero_mul]
  intro i hi
  rw [← wittVectorIffCoeff.mp he i (hi.trans_lt j.isLt)]
  exact fits_nmul hv _ i hi

private theorem fits_affine (hv : Fits w u j v) (ht : Fits w u j t) (n : ℕ) :
    Fits w u j (v - (n:W) * t - (n:W)^2) := by
  rw [← Nat.cast_pow, sub_eq_add_neg, sub_eq_add_neg]
  exact fits_add (fits_add hv (fits_neg (fits_nmul ht n))) (fits_neg (fits_nat w u j _))

omit [CharP k p] [Fact p.Prime] in
private theorem fits_input (s : ℕ → ℕ) (hs : Monotone s) (b : Fin 2) (j : Fin 22) :
    Fits (fun v => s v.1.2 * p^v.1.2) (s j.val) j (planeWitt k p b) := by
  intro i hi
  have hh : i < depInProof 2 22 b := hi.trans_lt j.isLt
  rw [planeWitt, aevalIdentityIdentity hh, X, globalB, monomial_mem_restrictSupport]
  left
  change Finsupp.weight (fun v : XY => s v.1.2 * p^v.1.2)
    (Finsupp.single (⟨(b,i),hh⟩ : XY) 1) ≤ s j.val * p^i
  erw [Finsupp.weight_single, one_smul]
  exact Nat.mul_le_mul_right _ (hs hi)

private theorem affine_weight (s : ℕ → ℕ) (hs : Monotone s) (i : Fin 5)
    (f : MvPolynomial XY k) (d : ℕ)
    (hf : ExpCardCondition (fun v : XY => s v.1.2 * p^v.1.2) f d) :
    ExpCardCondition (fun v : XY => s v.1.2 * p^v.1.2) (lowChange k p i f) d := by
  let w := fun v : XY => s v.1.2 * p^v.1.2
  suffices lowChange k p i f ∈ globalB k w d from (global_mem_iff ..).mp this
  refine weighted_subst w w (lowChange k p i).toRingHom ?_ ?_ f d hf
  · intro c
    change lowChange k p i (C c) ∈ _
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq, C_apply, globalB,
      monomial_mem_restrictSupport]
    exact Or.inl (by simp)
  · rintro ⟨⟨b,j⟩,hj⟩
    let t : Fin 22 := ⟨j,hj⟩
    have hx := fits_input (k := k) (p := p) s hs 0 t
    have hy := fits_input (k := k) (p := p) s hs 1 t
    erw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lowChange, markSubst, ev, aeval_X]
    fin_cases b
    · exact fits_affine hx hy i.val j le_rfl
    · exact hy j le_rfl

/-- Inverse mark changes preserve both cutoffs in the original 44-slot space. -/
theorem lowChange_mem (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : Fin 5) (f : MvPolynomial XY k) (hf : f ∈ contactSpace k p) :
    lowChange k p i f ∈ contactSpace k p := by
  rw [contact_mem] at hf ⊢
  constructor
  · have hw : (fun v : XY => 1 * p^v.1.2) = baseWeight p := by ext; simp [baseWeight]
    rw [← hw]
    exact affine_weight (fun _ => 1) monotone_const i f _ (by rw [hw]; exact hf.1)
  · exact affine_weight (fun j => j) monotone_id i f _ hf.2

end
end Buchi.S6
