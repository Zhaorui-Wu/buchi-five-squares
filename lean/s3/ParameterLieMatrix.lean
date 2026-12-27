import ParameterLie

open Matrix
namespace Buchi.S3
noncomputable section

abbrev LieMat (a : ℕ) (k : Type*) := Matrix (Fin (a+1)) (Fin (a+1)) k

variable {k : Type*} [Field k] [CharZero k] {a : ℕ}

/-- Column i at row i+r, extended by zero across both boundaries. -/
def lieEntry (A : LieMat a k) (i : ℕ) (r : ℤ) : k :=
  if hi : i ≤ a then
    if hj : 0 ≤ (i:ℤ)+r ∧ (i:ℤ)+r ≤ (a:ℤ) then
      A ⟨((i:ℤ)+r).toNat,by omega⟩ ⟨i,by omega⟩
    else 0
  else 0

omit [CharZero k] in
theorem lieEntry_out (A : LieMat a k) (i : ℕ) (r : ℤ)
    (h : (i:ℤ)+r < 0 ∨ (a:ℤ) < (i:ℤ)+r) : lieEntry A i r = 0 := by
  unfold lieEntry
  split_ifs <;> first | rfl | omega

omit [CharZero k] in
theorem lieEntry_inside (A : LieMat a k) (i j : Fin (a+1)) :
    lieEntry A i.val ((j.val:ℤ) - i.val) = A j i := by
  unfold lieEntry
  rw [dite_eq_left (by omega),dite_eq_left (by omega)]
  congr <;> omega

/-- Coefficients of B(e_i e_j) = A(e_i)e_j + e_i A(e_j) in the
product basis f_m, where e_i e_j = f_(i+j). -/
def LieProduct (A : LieMat a k) (B : LieMat (2*a) k) : Prop :=
  ∀ i ≤ a, ∀ j ≤ a, ∀ r : ℤ, lieEntry B (i+j) r = lieEntry A i r + lieEntry A j r

omit [CharZero k] in
theorem lieEntry_trace (A : LieMat a k) :
    (∑ i ∈ Finset.range (a+1), lieEntry A i 0) = A.trace := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => lieEntry A i 0),Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change lieEntry A i.val 0 = A i i
  simpa only [sub_self] using lieEntry_inside A i i

/-- Only the overlapping products e_(i+1) e_0 = e_i e_1 are needed. -/
theorem parameterLie_classify_rows (A : LieMat a k) (ht : A.trace = 0)
    (hprod : ∀ i, i < a → ∀ r, lieEntry A (i+1) r + lieEntry A 0 r =
      lieEntry A i r + lieEntry A 1 r) :
    ∃ b c d : k, A = lieMatrix a b c d := by
  have hout : ∀ i ≤ a, ∀ r, (i:ℤ)+r < 0 ∨ (a:ℤ) < (i:ℤ)+r → lieEntry A i r = 0 :=
    fun i _ r => lieEntry_out A i r
  obtain ⟨b,c,d,h⟩ := parameterLie_diagonals (lieEntry A) hout hprod
    ((lieEntry_trace A).trans ht)
  refine ⟨b,c,d,?_⟩
  ext j i
  rw [← lieEntry_inside A i j,h i.val (by omega),lieMatrix,Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem parameterLie_classify (A : LieMat a k) (B : LieMat (2*a) k)
    (ht : A.trace = 0) (h : LieProduct A B) :
    ∃ b c d : k, A = lieMatrix a b c d := by
  apply parameterLie_classify_rows A ht
  intro i hi r
  rw [← h (i+1) hi 0 (by omega),← h i hi.le 1 (by omega),add_zero]

omit [CharZero k] in
theorem lieEntry_lieMatrix (a : ℕ) (b c d : k) (i : ℕ) (hi : i ≤ a) (r : ℤ) :
    lieEntry (lieMatrix a b c d) i r =
      if r = -1 then (i:k)*b else
      if r = 0 then ((i:k) - (a:k)/2)*c else
      if r = 1 then ((a:k) - (i:k))*d else 0 := by
  unfold lieEntry
  rw [dite_eq_left hi]
  split
  · rw [lieMatrix,Matrix.of_apply]
    dsimp only
    split_ifs <;> first | rfl | omega
  · split_ifs with hm hz hp
    · rw [show i = 0 by omega,Nat.cast_zero,zero_mul]
    · omega
    · rw [show i = a by omega,sub_self,zero_mul]
    · rfl

omit [CharZero k] in
theorem lieMatrix_product (a : ℕ) (b c d : k) :
    LieProduct (lieMatrix a b c d) (lieMatrix (2*a) b c d) := by
  intro i hi j hj r
  rw [lieEntry_lieMatrix _ _ _ _ _ (by omega),lieEntry_lieMatrix _ _ _ _ _ hi,
    lieEntry_lieMatrix _ _ _ _ _ hj]
  push_cast
  split_ifs <;> ring

theorem lieMatrix_trace (a : ℕ) (b c d : k) : (lieMatrix a b c d).trace = 0 := by
  have hs : (∑ i ∈ Finset.range (a+1), (i:k)) * 2 = ((a:k)+1) * a := by
    rw [← Nat.cast_sum]
    have hh := Finset.sum_range_id_mul_two (a+1)
    rw [Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  rw [← lieEntry_trace]
  calc
    _ = ∑ i ∈ Finset.range (a+1), ((i:k)-(a:k)/2)*c := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [lieEntry_lieMatrix _ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      simp
    _ = 0 := by
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      linear_combination c*hs / 2

#print axioms parameterLie_classify
#print axioms lieMatrix_product
#print axioms lieMatrix_trace
end
end Buchi.S3
