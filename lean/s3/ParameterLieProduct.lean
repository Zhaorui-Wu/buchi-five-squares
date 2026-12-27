import ParameterLieSpace

open Matrix
namespace Buchi.S3
noncomputable section

variable {k : Type*} [Field k] {a : ℕ}

/-- Monomial multiplication table. Column (i,j) is the basis vector f_(i+j). -/
def lieTable (k : Type*) [Field k] (a : ℕ) :
    Matrix (Fin (2*a+1)) (Fin (a+1) × Fin (a+1)) k :=
  Matrix.of fun m p => if m.val = p.1.val + p.2.val then 1 else 0

/-- Applying A to the two factors of each column of the table. -/
def lieTableAct (A : LieMat a k) :
    Matrix (Fin (2*a+1)) (Fin (a+1) × Fin (a+1)) k :=
  Matrix.of fun m p =>
    (∑ u, lieTable k a m (u,p.2) * A u p.1) +
    (∑ u, lieTable k a m (p.1,u) * A u p.2)

private theorem lieTable_column (A : LieMat a k) (m : Fin (2*a+1))
    (i j : Fin (a+1)) (r : ℤ) (h : (m.val:ℤ) = i.val + (j.val:ℤ) + r) :
    (∑ u, lieTable k a m (u,j) * A u i) = lieEntry A i.val r := by
  by_cases hr : 0 ≤ (i.val:ℤ)+r ∧ (i.val:ℤ)+r ≤ (a:ℤ)
  · let u : Fin (a+1) := ⟨((i.val:ℤ)+r).toNat,by omega⟩
    have hu : (u.val:ℤ) = (i.val:ℤ)+r := Int.toNat_of_nonneg hr.1
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · rw [lieTable,Matrix.of_apply,ite_eq_left (by dsimp only; omega),one_mul]
      simpa only [hu,add_sub_cancel_left] using (lieEntry_inside A i u).symm
    · intro v _ hv
      rw [lieTable,Matrix.of_apply,ite_eq_right (by dsimp only; omega),zero_mul]
  · rw [lieEntry_out A _ _ (by omega)]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [lieTable,Matrix.of_apply,ite_eq_right (by dsimp only; omega),zero_mul]

private theorem lieTable_act_entry (A : LieMat a k) (m : Fin (2*a+1))
    (i j : Fin (a+1)) (r : ℤ) (h : (m.val:ℤ) = i.val + (j.val:ℤ) + r) :
    lieTableAct A m (i,j) = lieEntry A i.val r + lieEntry A j.val r := by
  change (∑ u, lieTable k a m (u,j) * A u i) +
    (∑ u, lieTable k a m (i,u) * A u j) = _
  rw [lieTable_column A m i j r h,← lieTable_column A m j i r (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  simp [lieTable,Nat.add_comm]

private theorem lieTable_mul_entry (B : LieMat (2*a) k) (m : Fin (2*a+1))
    (i j : Fin (a+1)) (r : ℤ) (h : (m.val:ℤ) = i.val + (j.val:ℤ) + r) :
    (B * lieTable k a) m (i,j) = lieEntry B (i.val+j.val) r := by
  let u : Fin (2*a+1) := ⟨i.val+j.val,by omega⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [lieTable,Matrix.of_apply,ite_eq_left rfl,mul_one]
    change B m u = lieEntry B u.val r
    have he : (m.val:ℤ)-u.val = r := by dsimp [u]; omega
    rw [← he,lieEntry_inside]
  · intro v _ hv
    rw [lieTable,Matrix.of_apply,ite_eq_right (fun he => hv (Fin.ext he)),mul_zero]

/-- Equivalence with the usual matrix equation for the product table. -/
theorem lieProduct_iff_table (A : LieMat a k) (B : LieMat (2*a) k) :
    LieProduct A B ↔ B * lieTable k a = lieTableAct A := by
  constructor
  · intro h
    ext m ⟨i,j⟩
    let r := (m.val:ℤ) - i.val - j.val
    have he : (m.val:ℤ) = i.val + (j.val:ℤ) + r := by unfold r; omega
    rw [lieTable_mul_entry B m i j r he,lieTable_act_entry A m i j r he]
    exact h _ (by omega) _ (by omega) _
  · intro h i hi j hj r
    by_cases hr : 0 ≤ (i:ℤ)+j+r ∧ (i:ℤ)+j+r ≤ 2*(a:ℤ)
    · let m : Fin (2*a+1) := ⟨((i:ℤ)+j+r).toNat,by omega⟩
      have he : (m.val:ℤ) = (i:ℤ)+j+r := Int.toNat_of_nonneg hr.1
      let I : Fin (a+1) := ⟨i,by omega⟩
      let J : Fin (a+1) := ⟨j,by omega⟩
      exact (lieTable_mul_entry B m I J r he).symm.trans
        ((congrArg (fun D => D m (I,J)) h).trans (lieTable_act_entry A m I J r he))
    · rw [lieEntry_out B _ _ (by omega),lieEntry_out A _ _ (by omega),
        lieEntry_out A _ _ (by omega),add_zero]

theorem mem_parameterLieSpace_table [CharZero k] (A : LieMat a k) :
    A ∈ parameterLieSpace k a ↔ A.trace = 0 ∧
      ∃ B : LieMat (2*a) k, B * lieTable k a = lieTableAct A :=
  (mem_parameterLieSpace A).trans (and_congr Iff.rfl (exists_congr (lieProduct_iff_table A)))

#print axioms mem_parameterLieSpace_table
end
end Buchi.S3
