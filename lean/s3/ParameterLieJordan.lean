import ParameterLieTrace

/-! The action on polynomials, and the Jordan string over a double root. -/
noncomputable section
namespace Buchi.S3

open Polynomial Matrix

variable {k : Type*} [Field k] {a : ℕ}

private theorem lie_row_term (a : ℕ) (b c d : k) (u : ℕ → k) (i j : Fin (a+1)) :
    lieMatrix a b c d i j * u j.val =
      (if j.val = i.val+1 then ((i.val:k)+1)*b*u (i.val+1) else 0) +
      (if j.val = i.val then ((i.val:k)-(a:k)/2)*c*u i.val else 0) +
      (if j.val = i.val-1 then
        (if i.val = 0 then 0 else ((a:k)-(↑(i.val-1):k))*d*u (i.val-1))
        else 0) := by
  simp only [lieMatrix, of_apply]
  by_cases hu : j.val = i.val+1
  · simp [hu, show i.val+1 ≠ i.val-1 by omega]
  by_cases he : j.val = i.val
  · rw [he]
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [show i.val ≠ i.val-1 by omega]
  by_cases hl : i.val = j.val+1
  · simp [hl, show j.val+1+1 ≠ j.val by omega, show j.val ≠ j.val+1+1 by omega]
  · simp only [ite_eq_right hu, ite_eq_right he, ite_eq_right hl, ite_eq_right (Ne.symm hu),
      ite_eq_right (Ne.symm he), zero_mul, zero_add]
    split_ifs <;> first | rfl | omega

/-- One row of the infinitesimal matrix, for a sequence extended by zero at a+1. -/
theorem lieMatrix_row (a : ℕ) (b c d : k) (u : ℕ → k) (hu : u (a+1) = 0)
    (i : Fin (a+1)) :
    (lieMatrix a b c d *ᵥ (fun j => u j.val)) i =
      ((i.val:k)+1)*b*u (i.val+1) + ((i.val:k)-(a:k)/2)*c*u i.val +
        (if i.val = 0 then 0 else ((a:k)-(↑(i.val-1):k))*d*u (i.val-1)) := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [lie_row_term, Finset.sum_add_distrib, lie_spike]
  rw [ite_eq_left i.isLt, ite_eq_left (show i.val-1 < a+1 by omega)]
  split
  · rfl
  · simp [show i.val = a by omega, hu]

/-- Standard coefficient column of a binary form in the chart (1,X). -/
def lieCol (a : ℕ) (P : k[X]) : Fin (a+1) → k := fun j => P.coeff j.val

/-- (b+cX-dX²)P' + a(dX-c/2)P, with factors grouped to expose its coefficients. -/
def lieOp (a : ℕ) (b c d : k) (P : k[X]) : k[X] :=
  C b * P.derivative + C c * (X * P.derivative) - C ((a:k)/2*c) * P +
    C d * (X * (C (a:k) * P - X * P.derivative))

theorem lieMatrix_mul_col (a : ℕ) (b c d : k) (P : k[X]) (hp : P.natDegree ≤ a) :
    lieMatrix a b c d *ᵥ lieCol a P = lieCol a (lieOp a b c d P) := by
  funext i
  unfold lieCol
  rw [lieMatrix_row a b c d P.coeff (coeff_eq_zero_of_natDegree_lt (by omega))]
  unfold lieOp
  cases i.val with
  | zero =>
    simp [coeff_derivative]
    ring
  | succ j =>
    cases j with
    | zero =>
      simp [coeff_C_mul, coeff_X_mul, coeff_derivative, -map_mul]
      ring
    | succ j =>
      simp [coeff_C_mul, coeff_X_mul, coeff_derivative, -map_mul]
      ring

variable [CharZero k]

theorem lie_double_root {b c d : k} (hd : d ≠ 0) (h : c^2+4*b*d = 0) :
    ∃ t : k, b = -d*t^2 ∧ c = 2*d*t := by
  refine ⟨c/(2*d), ?_, ?_⟩
  · field_simp
    linear_combination h
  · field_simp

theorem lieOp_shift (a n : ℕ) (d t : k) :
    lieOp a (-d*t^2) (2*d*t) d ((X - C t)^n) =
      C (((a:k) - n)*d) * (X - C t)^(n+1) := by
  have he : (a:k)/2*(2*d*t) = a*d*t := by ring
  unfold lieOp
  rw [he, derivative_X_sub_C_pow]
  cases n with
  | zero =>
    simp
    ring
  | succ n =>
    rw [Nat.add_one_sub_one, pow_succ _ (n+1), pow_succ _ n]
    simp only [map_mul, map_neg, map_pow, map_sub, map_ofNat]
    ring

/-- For d ≠ 0 the shifted powers are Jordan vectors, including the last kernel vector. -/
theorem lieMatrix_chain (a : ℕ) (d t : k) (n : ℕ) (hn : n ≤ a) :
    lieMatrix a (-d*t^2) (2*d*t) d *ᵥ lieCol a ((X - C t)^n) =
      (((a:k)-n)*d) • lieCol a ((X - C t)^(n+1)) := by
  rw [lieMatrix_mul_col _ _ _ _ _ (by simp [natDegree_pow, hn]), lieOp_shift]
  funext i
  simp only [lieCol, coeff_C_mul, Pi.smul_apply, smul_eq_mul]

omit [CharZero k] in
/-- At the other fixed point one works directly in the monomial basis. -/
theorem lieMatrix_chain_const (a : ℕ) (b : k) (n : ℕ) (hn : n ≤ a) :
    lieMatrix a b 0 0 *ᵥ lieCol a (X^n) =
      ((n:k)*b) • lieCol a (X^(n-1)) := by
  rw [lieMatrix_mul_col _ _ _ _ _ (by simpa using hn)]
  have h : lieOp a b 0 0 (X^n) = C ((n:k)*b) * X^(n-1) := by
    simp [lieOp, derivative_X_pow]
    ring
  rw [h]
  funext i
  simp only [lieCol, coeff_C_mul, Pi.smul_apply, smul_eq_mul]

#print axioms lieMatrix_chain
#print axioms lieMatrix_chain_const

end Buchi.S3
