import ParameterRatioPair

/-! Recover a parameter from one column in an arbitrary basis. -/
noncomputable section
namespace Buchi.S3

open Matrix Polynomial

variable {k ι : Type*} [Field k] {a : ℕ} [Fintype ι] [DecidableEq ι]
  {b c d : k}

theorem lie_power_intertwine (P : Matrix (Fin (a+1)) ι k) (A : Matrix ι ι k)
    (M : Matrix (Fin (a+1)) (Fin (a+1)) k) (hPA : P*A = M*P) (n : ℕ) :
    P * A^n = M^n * P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hPA,
      ← Matrix.mul_assoc, ← pow_succ]

variable [CharZero k]

theorem lie_ratio_columns (ha : 0 < a)
    (P : Matrix (Fin (a+1)) ι k) (Q : Matrix ι (Fin (a+1)) k) (A : Matrix ι ι k)
    (hPQ : P*Q = 1) (hPA : P*A = lieMatrix a b c d*P)
    (hne : lieMatrix a b c d ≠ 0) (ht : Matrix.trace (lieMatrix a b c d ^ 2) = 0) :
    ∃ j : ι, LieRatio (liePoly ((P*A^(a-1)).col j)) (liePoly ((P*A^a).col j)) := by
  let M := lieMatrix a b c d
  obtain ⟨hn, hz⟩ := lieMatrix_power ha hne ht
  have hp := lie_power_intertwine P A M hPA
  have hn' : M^a*P ≠ 0 := by
    intro h
    apply hn
    have h' := congrArg (fun T => T*Q) h
    simpa [Matrix.mul_assoc, hPQ] using h'
  obtain ⟨j,hj⟩ : ∃ j, (M^a*P).col j ≠ 0 := by
    by_contra! h
    apply hn'
    ext i j
    exact congrFun (h j) i
  refine ⟨j, ?_⟩
  rw [hp, hp]
  refine lie_ratio_pair ha ht ?_ ?_ hj
  · change M *ᵥ _ = _
    rw [← col_mul_eq_mulVec_col, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
  · change M *ᵥ _ = _
    rw [← col_mul_eq_mulVec_col, ← Matrix.mul_assoc, ← pow_succ']
    change (lieMatrix a b c d ^ (a+1) * P).col j = 0
    rw [hz, col_mul_eq_mulVec_col, zero_mulVec]

/-- Version with trace and nonvanishing verified in the basis used for estimates. -/
theorem lie_ratio_basis (ha : 0 < a)
    (P : Matrix (Fin (a+1)) ι k) (Q : Matrix ι (Fin (a+1)) k) (A : Matrix ι ι k)
    (hPQ : P*Q = 1) (hQP : Q*P = 1) (hPA : P*A = lieMatrix a b c d*P)
    (hne : A ≠ 0) (ht : Matrix.trace (A ^ 2) = 0) :
    ∃ j : ι, LieRatio (liePoly ((P*A^(a-1)).col j)) (liePoly ((P*A^a).col j)) := by
  refine lie_ratio_columns ha P Q A hPQ hPA ?_ ?_
  · intro h0
    apply hne
    have he := congrArg (fun T => Q*T) hPA
    simpa [← Matrix.mul_assoc, hQP, h0] using he
  · have he := lie_power_intertwine P A _ hPA 2
    calc
      _ = Matrix.trace (lieMatrix a b c d ^ 2 * (P * Q)) := by rw [hPQ, Matrix.mul_one]
      _ = Matrix.trace (P * A^2 * Q) := by rw [← Matrix.mul_assoc, he]
      _ = 0 := by rw [Matrix.trace_mul_cycle, hQP, Matrix.one_mul, ht]

#print axioms lie_ratio_basis

end Buchi.S3
