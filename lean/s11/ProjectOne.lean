import CramerBound

open Polynomial
namespace Buchi.S11
noncomputable section
variable {k : Type} [Field k]

private def assemble {n : ℕ} (c : Fin n → k[X]) : k[X][X] :=
  ∑ j, C (c j) * X ^ j.val

private theorem coeff_assemble {n : ℕ} (c : Fin n → k[X]) (i : Fin n) :
    (assemble c).coeff i.val = c i := by
  simp [assemble,finsetSum_coeff,Fin.val_inj]

private theorem assemble_support {n : ℕ} (c : Fin n → k[X]) (i : ℕ)
    (hi : i ∈ (assemble c).support) : i < n := by
  by_contra! h
  apply mem_support_iff.mp hi
  rw [assemble,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega : i ≠ j.val)]

private theorem assemble_degree {n D : ℕ} (c : Fin n → k[X]) (hc : ∀ j, (c j).natDegree ≤ D)
    (i : ℕ) (hi : i ∈ (assemble c).support) :
    ((assemble c).coeff i).natDegree + i ≤ D + (n-1) := by
  have ht := assemble_support c i hi
  rw [coeff_assemble c ⟨i,ht⟩]
  exact Nat.add_le_add (hc _) (by omega)

/-- The extra column makes the size positive even if both inputs are constants. -/
private abbrev Idx (F Q : k[X][X]) := Fin (Q.natDegree+1) ⊕ Fin F.natDegree

private def row (F Q : k[X][X]) (i : ℕ) (j : Idx F Q) : k[X] :=
  Sum.elim (fun a : Fin (Q.natDegree+1) => (X ^ a.val * F).coeff i)
    (fun b : Fin F.natDegree => (X ^ b.val * Q).coeff i) j

private def syl (F Q : k[X][X]) : Matrix (Idx F Q) (Idx F Q) k[X] :=
  Matrix.of fun i => row F Q (finSumFinEquiv i).val

private def target (F Q : k[X][X]) : Idx F Q → k[X] :=
  fun i => if (finSumFinEquiv i).val = 0 then 1 else 0

private theorem row_eq (F Q : k[X][X]) (w : Idx F Q → k[X]) (i : ℕ) :
    (assemble (w ∘ Sum.inl) * F + assemble (w ∘ Sum.inr) * Q).coeff i =
      dotProduct (row F Q i) w := by
  rw [dotProduct,Fintype.sum_sum_type]
  simp only [row,Sum.elim_inl,Sum.elim_inr,assemble,Function.comp_apply,Finset.sum_mul,
    mul_assoc,coeff_add,finsetSum_coeff,coeff_C_mul]
  simp only [mul_comm (w _)]

private theorem syl_identity (F Q : k[X][X]) (w : Idx F Q → k[X]) (A : k[X])
    (h : (syl F Q).mulVec w = A • target F Q) :
    C A = assemble (w ∘ Sum.inl) * F + assemble (w ∘ Sum.inr) * Q := by
  apply Polynomial.ext
  intro i
  rw [row_eq,coeff_C]
  by_cases hi : i < Q.natDegree + 1 + F.natDegree
  · obtain ⟨j,hj⟩ := finSumFinEquiv.surjective (⟨i,hi⟩ : Fin (Q.natDegree+1+F.natDegree))
    have he := congrFun h j
    simp only [Matrix.mulVec,syl,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,target,hj] at he
    rw [he]
    split <;> simp
  · rw [ite_eq_right (by omega : i ≠ 0)]
    symm
    apply Finset.sum_eq_zero
    rintro (j|j) _
    · simp only [row,Sum.elim_inl,coeff_X_pow_mul',ite_eq_left (by omega : j.val ≤ i),
        coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i-j.val),zero_mul]
    · simp only [row,Sum.elim_inr,coeff_X_pow_mul',ite_eq_left (by omega : j.val ≤ i),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i-j.val),zero_mul]

/-- In a kernel vector, F divides v*Q but cannot divide Q. The degree
    bound on v then forces v = 0 and hence also u = 0. -/
private theorem syl_kernel (F Q : k[X][X]) (hf : Prime F) (hn : ¬ F ∣ Q)
    (w : Idx F Q → k[X]) (hw : (syl F Q).mulVec w = 0) : w = 0 := by
  have he := syl_identity F Q w 0 (by rwa [zero_smul])
  rw [map_zero] at he
  have hv : assemble (w ∘ Sum.inr) = 0 := by
    have hd : F ∣ assemble (w ∘ Sum.inr) * Q := by
      rw [← dvd_add_right (dvd_mul_left F (assemble (w ∘ Sum.inl))),← he]
      exact dvd_zero _
    by_contra h
    have hlt := assemble_support (w ∘ Sum.inr) _
      (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr h))
    exact (not_le.mpr hlt) (natDegree_le_of_dvd ((hf.dvd_or_dvd hd).resolve_right hn) h)
  rw [hv,zero_mul,add_zero] at he
  have hu := (mul_eq_zero.mp he.symm).resolve_right hf.ne_zero
  funext i
  cases i with
  | inl i =>
    change (w ∘ Sum.inl) i = 0
    rw [← coeff_assemble (w ∘ Sum.inl) i,hu,coeff_zero]
  | inr i =>
    change (w ∘ Sum.inr) i = 0
    rw [← coeff_assemble (w ∘ Sum.inr) i,hv,coeff_zero]

private theorem shift_entry {F : k[X][X]} {R : ℕ}
    (hd : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ R) (i j : ℕ) :
    ((X ^ j * F).coeff i).natDegree ≤ R := by
  rw [coeff_X_pow_mul']
  split
  · by_cases hz : F.coeff (i-j) = 0
    · simp [hz]
    exact (Nat.le_add_right _ _).trans (hd _ (mem_support_iff.mpr hz))
  · simp

theorem project_one_le (F Q : k[X][X]) (hf : Prime F) (hn : ¬ F ∣ Q) (R : ℕ)
    (hR : 2 ≤ R) (dF : ∀ j ∈ F.support, (F.coeff j).natDegree + j ≤ R)
    (dQ : ∀ j ∈ Q.support, (Q.coeff j).natDegree + j ≤ R) :
    ∃ (A : k[X]) (u v : k[X][X]), A ≠ 0 ∧ A.natDegree ≤ 4*R^2 ∧
      (∀ j ∈ u.support, (u.coeff j).natDegree + j ≤ 4*R^2) ∧
      (∀ j ∈ v.support, (v.coeff j).natDegree + j ≤ 4*R^2) ∧
      C A = u*F + v*Q := by
  have hQ : Q ≠ 0 := fun hz => hn (hz.symm ▸ dvd_zero _)
  have hFdeg : F.natDegree ≤ R := (Nat.le_add_left _ _).trans
    (dF _ (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)))
  have hQdeg : Q.natDegree ≤ R := (Nat.le_add_left _ _).trans
    (dQ _ (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hQ)))
  have hM (i j : Idx F Q) : ((syl F Q) i j).natDegree ≤ R := by
    cases j with
    | inl j => exact shift_entry dF _ _
    | inr j => exact shift_entry dQ _ _
  have ht (i : Idx F Q) : (target F Q i).natDegree ≤ R := by
    unfold target
    split <;> simp
  obtain ⟨A,ha,da,w,dw,hw⟩ := cramer_bound (syl F Q) (target F Q) R hM ht
    (syl_kernel F Q hf hn)
  have hb : Fintype.card (Idx F Q) * R + R ≤ 4*R^2 := by
    simp only [Idx,Fintype.card_sum,Fintype.card_fin]
    have h := Nat.mul_le_mul_right R
      (show Q.natDegree + 1 + F.natDegree ≤ 2*R+1 by omega)
    nlinarith
  refine ⟨A,_,_,ha,da.trans ((Nat.le_add_right _ _).trans hb),?_,?_,syl_identity F Q w A hw⟩
  · intro j hj
    exact (assemble_degree _ (fun i => dw (.inl i)) j hj).trans
      ((Nat.add_le_add_left hQdeg _).trans hb)
  · intro j hj
    exact (assemble_degree _ (fun i => dw (.inr i)) j hj).trans
      ((Nat.add_le_add_left ((Nat.sub_le _ 1).trans hFdeg) _).trans hb)

theorem project_one (F Q : k[X][X]) (hf : Prime F) (hn : ¬ F ∣ Q) (R : ℕ)
    (hR : 2 ≤ R) (dF : ∀ j ∈ F.support, (F.coeff j).natDegree + j < R)
    (dQ : ∀ j ∈ Q.support, (Q.coeff j).natDegree + j < R) :
    ∃ (A : k[X]) (u v : k[X][X]), A ≠ 0 ∧ A.natDegree ≤ 4*R^2 ∧
      (∀ j ∈ u.support, (u.coeff j).natDegree + j ≤ 4*R^2) ∧
      (∀ j ∈ v.support, (v.coeff j).natDegree + j ≤ 4*R^2) ∧
      C A = u*F + v*Q :=
  project_one_le F Q hf hn R hR (fun i hi => (dF i hi).le) (fun i hi => (dQ i hi).le)

#print axioms project_one_le
#print axioms project_one
end
end Buchi.S11

