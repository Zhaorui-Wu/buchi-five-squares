import BranchClasses
open AlgebraicFunctionFields.V Module IntermediateField
noncomputable section
namespace Buchi.S4

variable {k F L : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field L] [Algebra F L]

open Polynomial in
theorem rootDegree {u : L} {f : F} (h : u ^ 2 = algebraMap F L f) :
    Module.Finite F F⟮u⟯ ∧ finrank F F⟮u⟯ ≤ 2 := by
  have hi : IsIntegral F u := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [h]; exact isIntegral_algebraMap)
  refine ⟨adjoin.finiteDimensional hi, ?_⟩
  rw [adjoin.finrank hi]
  have h' := minpoly.min F u (monic_X_pow_sub_C f (n := 2) (by decide)) (by simp [h])
  simpa only [natDegree_X_pow_sub_C] using natDegree_le_natDegree h'

/-- In any algebraically closed overfield, every square root of an
even-divisor function lies in the *same* extension of degree at most
four. The third nonconstant representative is absorbed using the cubic. -/
theorem Mark.rootContainer (M : Mark k F) (hg : genusImpl k F = 1)
    (L : Type) [Field L] [Algebra F L] [IsAlgClosed L] :
    ∃ W : IntermediateField F L, Module.Finite F W ∧ finrank F W ≤ 4 ∧
      ∀ (u : L) (f : F), u ^ 2 = algebraMap F L f →
        (∀ P : valuationSubringInProof k F, P.valuationIdentity f % 2 = 0) → u ∈ W := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L M.x) zero_lt_two
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F L (M.x - algebraMap k F M.a)) zero_lt_two
  obtain ⟨hxfin,hxdeg⟩ := rootDegree hx
  obtain ⟨hyfin,hydeg⟩ := rootDegree hy
  let W := F⟮x⟯ ⊔ F⟮y⟯
  have hxm : x ∈ W := (show F⟮x⟯ ≤ W from le_sup_left) (mem_adjoin_simple_self F x)
  have hym : y ∈ W := (show F⟮y⟯ ≤ W from le_sup_right) (mem_adjoin_simple_self F y)
  have hd : finrank F W ≤ 4 :=
    (finrank_sup_le _ _).trans (Nat.mul_le_mul hxdeg hydeg)
  have hr (r : F) (h : r ∈ M.representatives) :
      ∃ z ∈ W, z ^ 2 = algebraMap F L r := by
    classical
    simp only [Mark.representatives, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨1, one_mem _, by simp⟩
    · exact ⟨x,hxm,hx⟩
    · exact ⟨y,hym,hy⟩
    · refine ⟨algebraMap F L M.y / (x*y),
        div_mem (W.algebraMap_mem _) (mul_mem hxm hym), ?_⟩
      have hn := (map_ne_zero (algebraMap F L)).mpr
        (mul_ne_zero M.x_ne (M.shift_ne M.a))
      rw [div_pow, mul_pow, hx, hy, ← map_mul, ← map_pow, M.cubic, map_mul,
        mul_div_cancel_left₀ _ hn]
  refine ⟨W,inferInstance,hd,?_⟩
  intro u f hu he
  by_cases h : f = 0
  · simp [h] at hu
    rw [hu]
    exact zero_mem _
  obtain ⟨r,hr',w,hw⟩ := M.fourClasses hg h he
  obtain ⟨z,hz,hz'⟩ := hr r hr'
  have hs : u ^ 2 = (algebraMap F L w * z) ^ 2 := by
    rw [hu, hw, map_mul, map_pow, mul_pow, hz']
  have hm := W.mul_mem (W.algebraMap_mem w) hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e
  · exact e.symm ▸ hm
  · exact e.symm ▸ W.neg_mem hm

#print axioms Mark.rootContainer
end Buchi.S4
