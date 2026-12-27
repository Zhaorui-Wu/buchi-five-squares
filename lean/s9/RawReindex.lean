import InputEliminate06
import DoubleWitt

open MvPolynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S9

/-- Keep the level and mark the two §8 vectors by false and true, respectively. -/
def slotEquiv : XY ≃ Increments 21 where
  toFun x := (decide (x.1.1 = 1), ⟨x.1.2, x.2⟩)
  invFun x := ⟨(if x.1 then 1 else 0, x.2.val), x.2.isLt⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨b,j⟩
    cases b <;> rfl

theorem slot_weight (p : ℕ) (a : XY →₀ ℕ) :
    Finsupp.weight (rawWt p) (a.mapDomain slotEquiv) = Finsupp.weight (baseWeight p) a := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
  · rfl
  · simp
  · simp [add_mul]

variable {k : Type} [CommSemiring k]

theorem raw_reindex_iff (p : ℕ) (f : MvPolynomial XY k) {d : ℕ} :
    ExpCardCondition (baseWeight p) f d ↔
      ∀ β ∈ (rename slotEquiv f).support, Finsupp.weight (rawWt p) β ≤ d := by
  constructor
  · intro hf β hβ
    obtain ⟨a, rfl, ha⟩ := coeff_rename_ne_zero slotEquiv f β (mem_support_iff.mp hβ)
    rw [slot_weight]
    exact hf a (mem_support_iff.mpr ha)
  · intro hg a ha
    rw [← slot_weight p a]
    apply hg
    rw [mem_support_iff, coeff_rename_mapDomain _ slotEquiv.injective]
    exact mem_support_iff.mp ha

theorem raw_reindex (p : ℕ) (f : MvPolynomial XY k) {d : ℕ}
    (hf : ExpCardCondition (baseWeight p) f d) :
    ∀ β ∈ (rename slotEquiv f).support, Finsupp.weight (rawWt p) β ≤ d :=
  (raw_reindex_iff p f).mp hf

theorem raw_reindex_ne_zero (f : MvPolynomial XY k) : rename slotEquiv f ≠ 0 ↔ f ≠ 0 :=
  (rename_eq_zero_iff_of_injective f slotEquiv.injective).not

#print axioms raw_reindex_iff
#print axioms raw_reindex_ne_zero
end Buchi.S9
