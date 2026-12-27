import ParameterLieNullLine

/-! The length of the Jordan string, in standard monomial coordinates. -/
noncomputable section
namespace Buchi.S3

open Polynomial Matrix

variable {k : Type*} [Field k] {a : ℕ}
  {M : Matrix (Fin (a+1)) (Fin (a+1)) k}

/-- Shifted monomials span the columns: their coefficient matrix is unitriangular. -/
theorem lieCol_annihilate (t : k)
    (h : ∀ n ≤ a, M *ᵥ lieCol a ((X - C t)^n) = 0) : M = 0 := by
  let B : Matrix (Fin (a+1)) (Fin (a+1)) k :=
    Matrix.of fun i j => lieCol a ((X - C t)^j.val) i
  have hB : B.IsUpperTriangular := by
    intro i j hji
    exact coeff_eq_zero_of_natDegree_lt (by
      simpa [natDegree_pow] using (show j.val < i.val from hji))
  have hD (i : Fin (a+1)) : B i i = 1 := by
    simpa [B, lieCol, natDegree_pow] using ((monic_X_sub_C t).pow i.val).coeff_natDegree
  have hU : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hB]
    simp [hD]
  apply hU.mul_right_cancel
  rw [zero_mul]
  ext i j
  exact congrFun (h j.val (by omega)) i

private theorem lie_chain_power (E : ℕ → Fin (a+1) → k)
    (hl : E a ≠ 0) (hz : M *ᵥ E a = 0)
    (hstep : ∀ i < a, ∃ c : k, c ≠ 0 ∧ M *ᵥ E i = c • E (i+1)) :
    M^a ≠ 0 ∧ ∀ i ≤ a, M^(a+1) *ᵥ E i = 0 := by
  have aux (n : ℕ) : ∀ i, i+n = a →
      M^n *ᵥ E i ≠ 0 ∧ M^(n+1) *ᵥ E i = 0 := by
    induction n with
    | zero =>
      rintro i hi
      obtain rfl : i = a := by omega
      simpa using And.intro hl hz
    | succ n ih =>
      intro i hi
      obtain ⟨c,hc,he⟩ := hstep i (by omega)
      obtain ⟨hn,hn'⟩ := ih (i+1) (by omega)
      constructor
      · rw [pow_succ, ← mulVec_mulVec, he, mulVec_smul]
        exact smul_ne_zero hc hn
      · rw [pow_succ, ← mulVec_mulVec, he, mulVec_smul, hn', smul_zero]
  constructor
  · intro he
    apply (aux a 0 (by omega)).1
    rw [he, zero_mulVec]
  · intro i hi
    rw [congrArg (fun n : ℕ => M^n) (show a+1 = i+(a-i+1) by omega),
      pow_add, ← mulVec_mulVec,
      (aux (a-i) i (by omega)).2, mulVec_zero]

variable [CharZero k] {b c d : k}

/-- A nonzero isotropic binary operator on degree-a forms has exact index a+1. -/
theorem lieMatrix_power (ha : 0 < a) (hne : lieMatrix a b c d ≠ 0)
    (ht : Matrix.trace (lieMatrix a b c d ^ 2) = 0) :
    lieMatrix a b c d ^ a ≠ 0 ∧ lieMatrix a b c d ^ (a+1) = 0 := by
  have h := lieMatrix_discriminant_zero ha ht
  by_cases hd : d = 0
  · subst d
    have hc : c = 0 := by simpa using h
    subst c
    have hb : b ≠ 0 := by
      intro hzero
      apply hne
      subst b
      ext i j
      simp [lieMatrix]
    let E (i : ℕ) := lieCol a ((X : k[X])^(a-i))
    have hl : E a ≠ 0 := by
      intro h0
      simpa [E, lieCol] using congrFun h0 0
    have hz : lieMatrix a b 0 0 *ᵥ E a = 0 := by
      unfold E
      rw [lieMatrix_chain_const _ _ _ (by omega), Nat.sub_self, Nat.cast_zero,
        zero_mul, zero_smul]
    obtain ⟨h₁,h₂⟩ := lie_chain_power E hl hz (by
      intro i hi
      refine ⟨((↑(a-i) : k)*b), mul_ne_zero (by exact_mod_cast (show a-i ≠ 0 by omega)) hb, ?_⟩
      unfold E
      rw [lieMatrix_chain_const _ _ _ (by omega), Nat.sub_sub])
    refine ⟨h₁, lieCol_annihilate 0 ?_⟩
    intro n hn
    simpa [E, Nat.sub_sub_self hn] using h₂ (a-n) (by omega)
  · obtain ⟨t,rfl,rfl⟩ := lie_double_root hd h
    let E (i : ℕ) := lieCol a ((X - C t)^i)
    have hl : E a ≠ 0 := by
      intro h0
      have hm := ((monic_X_sub_C t).pow a).coeff_natDegree
      have he : E a (Fin.last a) = 1 := by simpa [E, lieCol, natDegree_pow] using hm
      rw [h0, Pi.zero_apply] at he
      exact zero_ne_one he
    have hz : lieMatrix a (-d*t^2) (2*d*t) d *ᵥ E a = 0 := by
      unfold E
      rw [lieMatrix_chain _ _ _ _ le_rfl, sub_self, zero_mul, zero_smul]
    obtain ⟨h₁,h₂⟩ := lie_chain_power E hl hz (by
      intro i hi
      exact ⟨((a:k)-i)*d, mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hi.ne')) hd,
        lieMatrix_chain a d t i hi.le⟩)
    exact ⟨h₁, lieCol_annihilate t h₂⟩

#print axioms lieMatrix_power

end Buchi.S3
