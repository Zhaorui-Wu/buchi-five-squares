import ParameterRatioPower

/-! The penultimate member of a maximal string divided by its end is a parameter. -/
noncomputable section
namespace Buchi.S3

open Polynomial Matrix

variable {k : Type*} [Field k] {a : ℕ}

def liePoly (v : Fin (a+1) → k) : k[X] := ∑ i, C (v i) * X^i.val

theorem liePoly_col (P : k[X]) (hP : P.natDegree ≤ a) :
    liePoly (lieCol a P) = P := by
  unfold liePoly lieCol
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X^i)]
  exact (P.as_sum_range_C_mul_X_pow' (by omega)).symm

theorem liePoly_smul (u : k) (v : Fin (a+1) → k) :
    liePoly (u • v) = C u * liePoly v := by
  simp [liePoly, Finset.mul_sum, mul_assoc]

theorem liePoly_add (v w : Fin (a+1) → k) :
    liePoly (v + w) = liePoly v + liePoly w := by
  simp [liePoly, add_mul, Finset.sum_add_distrib]

/-- A nondegenerate fractional linear quotient; common factors need not be removed. -/
def LieRatio (p q : k[X]) : Prop :=
  q ≠ 0 ∧ ∃ u v w z : k, u*z-v*w ≠ 0 ∧
    p * (C w*X + C z) = q * (C u*X + C v)

variable [CharZero k] {b c d : k} {v w : Fin (a+1) → k}

omit [CharZero k] in
theorem LieRatio.combine {F G : k[X]} (h : LieRatio F G) (s t u : k) (hs : s ≠ 0)
    (ht : t ≠ 0) : LieRatio (C s * F + C u * G) (C t * G) := by
  obtain ⟨hg, b, c, d, e, hdet, he⟩ := h
  refine ⟨mul_ne_zero (C_ne_zero.mpr ht) hg, s*b+u*d, s*c+u*e, t*d, t*e, ?_, ?_⟩
  · rw [show (s*b+u*d)*(t*e)-(s*c+u*e)*(t*d) = s*t*(b*e-c*d) by ring]
    exact mul_ne_zero (mul_ne_zero hs ht) hdet
  · simp only [map_add, map_mul]
    linear_combination C s * C t * he

omit [CharZero k] in
private theorem lie_ratio_step (M : Matrix (Fin (a+1)) (Fin (a+1)) k) (U V : Fin (a+1) → k)
    (m : k) (hl : m ≠ 0) (hUV : M *ᵥ U = m • V)
    (hker : ∀ y, M *ᵥ y = 0 → ∃ t : k, y = t • V)
    (huv : LieRatio (liePoly U) (liePoly V))
    (hv : M *ᵥ v = w) (hw : M *ᵥ w = 0) (hn : w ≠ 0) :
    LieRatio (liePoly v) (liePoly w) := by
  obtain ⟨t, ht⟩ := hker w hw
  have ht' : t ≠ 0 := fun h0 => hn (by rw [ht, h0, zero_smul])
  obtain ⟨u, hu⟩ := hker (v - (t/m) • U) (by
    rw [mulVec_sub, hv, mulVec_smul, hUV, smul_smul, div_mul_cancel₀ _ hl, ht, sub_self])
  rw [sub_eq_iff_eq_add'.mp hu, ht, liePoly_add, liePoly_smul, liePoly_smul, liePoly_smul]
  exact huv.combine _ _ u (div_ne_zero ht' hl) ht'

/-- Any two successive vectors terminating at a nonzero kernel vector give a generator. -/
theorem lie_ratio_pair (ha : 0 < a) (ht : Matrix.trace (lieMatrix a b c d ^ 2) = 0)
    (hv : lieMatrix a b c d *ᵥ v = w) (hw : lieMatrix a b c d *ᵥ w = 0) (hn : w ≠ 0) :
    LieRatio (liePoly v) (liePoly w) := by
  have h := lieMatrix_discriminant_zero ha ht
  by_cases hd : d = 0
  · subst d
    have hc : c = 0 := by simpa using h
    subst c
    have hb : b ≠ 0 := by
      intro hzero
      subst b
      have hz : lieMatrix a (0:k) 0 0 = 0 := by ext; simp [lieMatrix]
      exact hn (by rw [← hv, hz, zero_mulVec])
    refine lie_ratio_step _ (lieCol a X) (lieCol a 1) b hb ?_ ?_ ?_ hv hw hn
    · simpa using lieMatrix_chain_const a b 1 ha
    · exact fun y hy => ⟨_, lieMatrix_kernel_const hb hy⟩
    · rw [liePoly_col _ (by rw [natDegree_X]; omega), liePoly_col _ (by simp)]
      exact ⟨one_ne_zero, 1, 0, 0, 1, by simp, by simp⟩
  · obtain ⟨t, rfl, rfl⟩ := lie_double_root hd h
    refine lie_ratio_step _ (lieCol a ((X - C t)^(a-1))) (lieCol a ((X - C t)^a))
      d hd ?_ ?_ ?_ hv hw hn
    · rw [lieMatrix_chain _ _ _ _ (by omega), Nat.sub_add_cancel ha,
        Nat.cast_sub ha, Nat.cast_one, sub_sub_cancel, one_mul]
    · exact fun y hy => ⟨_, lieMatrix_kernel_shift t hd hy⟩
    · rw [liePoly_col _ (by simp [natDegree_pow]), liePoly_col _ (by simp [natDegree_pow])]
      refine ⟨pow_ne_zero _ (X_sub_C_ne_zero t), 0, 1, 1, -t, by simp, ?_⟩
      simp only [map_neg, map_one, map_zero, one_mul, zero_mul, zero_add, mul_one,
        ← sub_eq_add_neg, ← pow_succ, Nat.sub_add_cancel ha]

#print axioms lie_ratio_pair

end Buchi.S3
