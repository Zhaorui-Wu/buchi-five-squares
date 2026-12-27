import SpecializeTracePlane

open Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K : Type} [Field K] {n : ℕ}

/-- In the monic companion matrix, the y-index records the remaining
weight. Bounding degree without this weight would lose a factor n. -/
theorem companionWeight (p : Fin n → Polynomial K) (hp : ∀ i, (p i).natDegree ≤ n-i.val)
    (i j : Fin n) (h : planeCompanion p i j ≠ 0) :
    (planeCompanion p i j).natDegree + i.val ≤ 1+j.val := by
  unfold planeCompanion at *
  simp only [Matrix.of_apply] at *
  split_ifs at * with he hs
  · rw [natDegree_neg]
    have := hp i
    omega
  · rw [natDegree_one]
    omega
  · contradiction

theorem powerWeight (p : Fin n → Polynomial K) (hp : ∀ i, (p i).natDegree ≤ n-i.val)
    (t : ℕ) (i j : Fin n) (h : ((planeCompanion p)^t) i j ≠ 0) :
    (((planeCompanion p)^t) i j).natDegree + i.val ≤ t+j.val := by
  induction t generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply] at h ⊢
    split_ifs at *
    · subst i; simp
    · contradiction
  | succ t ih =>
    rw [pow_succ',Matrix.mul_apply] at h ⊢
    let f (u : Fin n) := planeCompanion p i u * ((planeCompanion p)^t) u j
    have he (u) (hu : f u ≠ 0) : (f u).natDegree + i.val ≤ t.succ+j.val := by
      have h₁ := companionWeight p hp i u (left_ne_zero_of_mul hu)
      have h₂ := ih u (right_ne_zero_of_mul hu)
      apply (Nat.add_le_add_right natDegree_mul_le _).trans
      omega
    obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hi := (Nat.le_add_left _ _).trans (he u hu)
    rw [← Nat.le_sub_iff_add_le hi]
    apply natDegree_sum_le_of_forall_le
    intro v _
    by_cases hv : f v = 0
    · change (f v).natDegree ≤ _
      simp [hv]
    exact (Nat.le_sub_iff_add_le hi).mpr (he v hv)

theorem gramDegree (p : Fin n → Polynomial K) (hp : ∀ i, (p i).natDegree ≤ n-i.val)
    (hn : n ≤ B) : (planeGram p).det.natDegree ≤ 2*B^2 := by
  have hg (i j : Fin n) : (planeGram p i j).natDegree ≤ 2*B := by
    simp only [planeGram,Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
    apply natDegree_sum_le_of_forall_le
    intro u _
    by_cases h : ((planeCompanion p)^(i.val+j.val)) u u = 0
    · simp [h]
    exact (Nat.le_of_add_le_add_right (powerWeight p hp _ _ _ h)).trans (by omega)
  apply (degreeDet _ hg).trans
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ hn).trans (by decide +kernel)

#print axioms gramDegree
end Buchi.S4.Window.NF.RR
