import RootField
open IntermediateField PowerSeries
namespace Buchi.S4
noncomputable section
variable {k : Type} [Field k] [CharZero k] {E : IntermediateField ℚ k}

def firstNonzero (s : PowerSeries k) := coeff 0 (divXPowOrder s)

theorem firstNonzero_mem {s : PowerSeries k} (h : ∀ n, coeff n s ∈ E) :
    firstNonzero s ∈ E := by
  rw [firstNonzero,coeff_divXPowOrder]; exact h _

theorem firstNonzero_sq_mem {s : PowerSeries k} (h : ∀ n, coeff n (s^2) ∈ E) :
    firstNonzero s ^ 2 ∈ E := by
  have hs := firstNonzero_mem h
  rwa [firstNonzero,divXPowOrder_pow,coeff_zero_eq_constantCoeff_apply,map_pow,
    ← coeff_zero_eq_constantCoeff_apply] at hs

theorem recover_all {f : PowerSeries k} (h : ∀ n, coeff n (f^2) ∈ E)
    (ha : firstNonzero f ∈ E) (n : ℕ) : coeff n f ∈ E := by
  by_cases hf : f = 0
  · rw [hf,map_zero]; exact E.zero_mem
  let g := divXPowOrder f
  have hg (n : ℕ) : coeff n (g ^ 2) ∈ E := by
    unfold g
    rw [← divXPowOrder_pow,coeff_divXPowOrder]
    exact h _
  have hn : coeff 0 g ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact mt constantCoeff_divXPowOrder_eq_zero_iff.mp hf
  have hrec := germ_recover E g hg ha hn
  rw [← X_pow_order_mul_divXPowOrder (f := f),coeff_X_pow_mul']
  split
  · exact hrec _
  · exact zero_mem _

open MordellPlaneCurves.Arithmetic.PlaneModel
local notation "AA" => AlgebraicNumbers
variable {L : IntermediateField ℚ AA} {r w : PowerSeries AA}

theorem rootField_eq {a : AA} (ha : a ∈ L)
    (hr : ∀ n, coeff n (r^2) ∈ L) (hw : w^2 = r - C a) :
    rootField L r w = L ⊔ ℚ⟮firstNonzero r,firstNonzero w⟯ := by
  let K := L ⊔ ℚ⟮firstNonzero r,firstNonzero w⟯
  have hle : L ≤ K := le_sup_left
  have hb : ℚ⟮firstNonzero r,firstNonzero w⟯ ≤ K := le_sup_right
  have hx : ∀ n, coeff n r ∈ K :=
    recover_all (fun n => hle (hr n)) (hb (subset_adjoin ℚ _ (by simp)))
  have hy (n : ℕ) : coeff n (w^2) ∈ K := by
    rw [hw,map_sub,coeff_C]
    apply sub_mem (hx n)
    split
    · exact hle ha
    · exact zero_mem _
  apply le_antisymm
  · exact rootField_le.mpr ⟨hle,hx,recover_all hy (hb (subset_adjoin ℚ _ (by simp)))⟩
  obtain ⟨h1,h2,h3⟩ := rootField_le.mp (show rootField L r w ≤ rootField L r w from le_rfl)
  apply sup_le h1 (adjoin_le_iff.mpr ?_)
  exact Set.insert_subset (firstNonzero_mem h2) (Set.singleton_subset_iff.mpr (firstNonzero_mem h3))

#print axioms rootField_eq
end
end Buchi.S4
