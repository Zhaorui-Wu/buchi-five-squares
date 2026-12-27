import ParameterLie

/-! The trace form on the infinitesimal action on homogeneous binary forms. -/

namespace Buchi.S3

variable {k : Type*} [Field k] {a : ℕ}

theorem lie_spike (a m : ℕ) (x : k) :
    (∑ j : Fin (a+1), if j.val = m then x else 0) =
      if m < a+1 then x else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = m then x else 0)]
  simp

private theorem lie_return (a : ℕ) (b c d : k) (i j : Fin (a+1)) :
    lieMatrix a b c d i j * lieMatrix a b c d j i =
      (if j.val = i.val-1 then (i.val:k)*((a:k)-i.val+1)*b*d else 0) +
      (if j.val = i.val then ((i.val:k)-(a:k)/2)^2*c^2 else 0) +
      (if j.val = i.val+1 then ((i.val:k)+1)*((a:k)-i.val)*b*d else 0) := by
  have hp : (if j.val = i.val-1 then (i.val:k)*((a:k)-i.val+1)*b*d else 0) =
      if j.val+1 = i.val then (i.val:k)*((a:k)-i.val+1)*b*d else 0 := by
    by_cases h : i.val = 0
    · simp [h]
    · simp only [show j.val = i.val-1 ↔ j.val+1 = i.val by omega]
  rw [hp]
  simp only [lieMatrix, Matrix.of_apply]
  by_cases hl : j.val+1 = i.val
  · simp [← hl]
    split_ifs <;> first | omega | ring
  by_cases he : j.val = i.val
  · simp [he]
    ring
  by_cases hu : j.val = i.val+1
  · simp [hu]
    split_ifs <;> first | omega | ring
  simp [hl, he, hu, Ne.symm he, Ne.symm hu, Ne.symm hl]

/-- The two boundary terms vanish automatically at the ends of the string. -/
theorem lieMatrix_sq_diag (a : ℕ) (b c d : k) (i : Fin (a+1)) :
    (lieMatrix a b c d ^ 2) i i =
      (i.val:k)*((a:k)-i.val+1)*b*d + ((i.val:k)-(a:k)/2)^2*c^2 +
      ((i.val:k)+1)*((a:k)-i.val)*b*d := by
  rw [pow_two, Matrix.mul_apply]
  simp_rw [lie_return, Finset.sum_add_distrib, lie_spike]
  rw [ite_eq_left (by omega), ite_eq_left i.isLt]
  split
  · rfl
  · simp [show i.val = a by omega]

variable [CharZero k]

private theorem lie_sum (A b c d : k) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i:k)*(A-i+1)*b*d + ((i:k)-A/2)^2*c^2 +
      ((i:k)+1)*(A-i)*b*d)) =
    n * ((((n:k)-1)*(2*n-1)/6 - A*(n-1)/2 + A^2/4)*c^2 +
      (A*n - ((n:k)-1)*(2*n-1)/3)*b*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The trace form is a fixed multiple of the binary quadratic discriminant. -/
theorem lieMatrix_trace_sq (a : ℕ) (b c d : k) :
    Matrix.trace (lieMatrix a b c d ^ 2) =
      (a:k)*(a+1)*(a+2)/12 * (c^2 + 4*b*d) := by
  simp only [Matrix.trace, Matrix.diag_apply, lieMatrix_sq_diag]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (i:k)*((a:k)-i+1)*b*d + ((i:k)-(a:k)/2)^2*c^2 + ((i:k)+1)*((a:k)-i)*b*d)]
  rw [lie_sum, Nat.cast_add, Nat.cast_one]
  ring

theorem lieMatrix_discriminant_zero {b c d : k} (ha : 0 < a)
    (h : Matrix.trace (lieMatrix a b c d ^ 2) = 0) : c^2 + 4*b*d = 0 := by
  rw [lieMatrix_trace_sq] at h
  have hn : (a:k)*(a+1)*(a+2)/12 ≠ 0 := by
    have ha' : (a:k) ≠ 0 := by exact_mod_cast ha.ne'
    have h₁ : (a:k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have h₂ : (a:k)+2 ≠ 0 := by exact_mod_cast (show a+2 ≠ 0 by omega)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ha' h₁) h₂) (by norm_num)
  exact (mul_eq_zero.mp h).resolve_left hn

#print axioms lieMatrix_discriminant_zero

end Buchi.S3
