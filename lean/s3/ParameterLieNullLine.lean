import ParameterLieJordan

/-! The null line of a nonzero infinitesimal binary operator of zero trace square. -/

namespace Buchi.S3

open Polynomial Matrix

variable {k : Type*} [Field k] [CharZero k] {a : ℕ} {b c d : k}
  {v : Fin (a+1) → k}

omit [CharZero k] in
private theorem lie_extend (v : Fin (a+1) → k) :
    ∃ u : ℕ → k, u (a+1) = 0 ∧ (fun i : Fin (a+1) => u i.val) = v := by
  refine ⟨fun i => if h : i < a+1 then v ⟨i, h⟩ else 0, by simp, ?_⟩
  funext i
  exact dite_eq_left i.isLt

/-- When d is nonzero, backwards recurrence is possible from the top coefficient. -/
theorem lieMatrix_kernel_last (hd : d ≠ 0) (hv : lieMatrix a b c d *ᵥ v = 0)
    (hl : v (Fin.last a) = 0) : v = 0 := by
  obtain ⟨u, hu, e⟩ := lie_extend v
  have step (m : ℕ) (hm : m < a) (h₁ : u (m+1) = 0) (h₂ : u (m+2) = 0) : u m = 0 := by
    have hr := lieMatrix_row a b c d u hu ⟨m+1, by omega⟩
    rw [e, hv] at hr
    have hn : (a:k) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
    simpa [h₁, h₂, hn, hd] using hr.symm
  have hz (n : ℕ) : ∀ m : ℕ, m+n = a → u m = 0 ∧ u (m+1) = 0 := by
    induction n with
    | zero =>
      intro m h
      obtain rfl : m = a := by omega
      exact ⟨(congrFun e (Fin.last m)).trans hl, hu⟩
    | succ n ih =>
      intro m h
      obtain ⟨h₁,h₂⟩ := ih (m+1) (by omega)
      exact ⟨step m (by omega) h₁ h₂, h₁⟩
  rw [← e]
  funext i
  exact (hz (a-i.val) i.val (by omega)).1

theorem lieMatrix_kernel_shift (t : k) (hd : d ≠ 0)
    (hv : lieMatrix a (-d*t^2) (2*d*t) d *ᵥ v = 0) :
    v = v (Fin.last a) • lieCol a ((X - C t)^a) := by
  have h : lieMatrix a (-d*t^2) (2*d*t) d *ᵥ lieCol a ((X - C t)^a) = 0 := by
    rw [lieMatrix_chain _ _ _ _ le_rfl, sub_self, zero_mul, zero_smul]
  have hm : lieCol a ((X - C t)^a) (Fin.last a) = 1 := by
    simpa [lieCol, natDegree_pow] using ((monic_X_sub_C t).pow a).coeff_natDegree
  apply sub_eq_zero.mp
  apply lieMatrix_kernel_last (b := -d*t^2) (c := 2*d*t) hd
  · rw [mulVec_sub, mulVec_smul, hv, h, smul_zero, sub_self]
  · rw [Pi.sub_apply, Pi.smul_apply, hm, smul_eq_mul, mul_one, sub_self]

theorem lieMatrix_kernel_const (hb : b ≠ 0) (hv : lieMatrix a b 0 0 *ᵥ v = 0) :
    v = v 0 • lieCol a (1 : k[X]) := by
  obtain ⟨u, hu, e⟩ := lie_extend v
  funext i
  obtain ⟨m, hm⟩ := i
  cases m with
  | zero => simp [lieCol]
  | succ n =>
    have hr := lieMatrix_row a b 0 0 u hu ⟨n, by omega⟩
    rw [e, hv] at hr
    have hn : (n:k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn' : u (n+1) = 0 := by simpa [hb, hn] using hr.symm
    change v ⟨n+1, hm⟩ = _
    rw [(congrFun e ⟨n+1, hm⟩).symm]
    simp [hn', lieCol, coeff_one]

/-- The null line of a nonzero trace-square-zero matrix consists of pure powers.
The two alternatives are the affine root and the point at infinity. -/
theorem lieMatrix_kernel (ha : 0 < a) (hne : lieMatrix a b c d ≠ 0)
    (ht : Matrix.trace (lieMatrix a b c d ^ 2) = 0) (hv : lieMatrix a b c d *ᵥ v = 0) :
    (∃ t : k, v = v (Fin.last a) • lieCol a ((X - C t)^a)) ∨
      v = v 0 • lieCol a (1 : k[X]) := by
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
    exact Or.inr (lieMatrix_kernel_const hb hv)
  · obtain ⟨t,rfl,rfl⟩ := lie_double_root hd h
    exact Or.inl ⟨t, lieMatrix_kernel_shift t hd hv⟩

#print axioms lieMatrix_kernel

end Buchi.S3
