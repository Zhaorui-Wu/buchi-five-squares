import Mathlib

/-! Clearing one common denominator in a Laurent chart preserves both
the quadratic relation and the exclusion of a consecutive-square tuple. -/

namespace Buchi.S2
variable {k D : Type} [Field k] [Field D] [Algebra k D]
local notation "emb" => HahnSeries.ofPowerSeries ℤ k

theorem branchSections (b : Fin 5 → D) (ι : D →ₐ[k] LaurentSeries k)
    (w : PowerSeries k) (y : Fin 5 → PowerSeries k) (hw : w ≠ 0)
    (hy : ∀ i, emb (y i) = emb w * ι (b i))
    (hs : ∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2)
    (hn : ¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2) :
    ∃ u v : PowerSeries k,
      (∀ i : Fin 5, y i ^ 2 = u + i.val*v + (i.val : PowerSeries k)^2*w^2) ∧
      ¬ ∃ a : PowerSeries k, ∀ i : Fin 5, y i^2 = (a+i.val*w)^2 := by
  have hi : Function.Injective (emb) := HahnSeries.ofPowerSeries_injective
  refine ⟨y 0^2, y 1^2 - y 0^2 - w^2, ?_, ?_⟩
  · intro i
    apply hi
    have h := congrArg ι (hs i)
    simp only [map_pow,map_add,map_mul,map_natCast,map_sub,map_one,hy] at h ⊢
    linear_combination (emb w)^2 * h
  · rintro ⟨a,ha⟩
    have h₀ : a^2 = y 0^2 := by simpa using (ha 0).symm
    obtain ⟨z,hz⟩ : ∃ z : D, emb a = emb w * ι z := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₀ with h|h
      · exact ⟨b 0,by rw [h,hy]⟩
      · exact ⟨-b 0,by rw [h,map_neg,hy,map_neg,mul_neg]⟩
    have hw' := (map_ne_zero_iff (emb) hi).mpr hw
    apply hn
    refine ⟨z,fun i => ι.injective ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hw')
    have h := congrArg (emb) (ha i)
    simp only [map_pow,map_add,map_mul,map_natCast,hy,hz] at h ⊢
    rw [←mul_pow,←mul_pow,mul_add,mul_comm (emb w) (i.val:LaurentSeries k)]
    exact h

#print axioms branchSections
end Buchi.S2
