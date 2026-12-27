import Mathlib

open Matrix Polynomial
namespace Buchi.S11

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]

/-- The Leibniz expansion uses just one entry from each column. -/
theorem det_bound_cols (M : Matrix ι ι k[X]) (d : ι → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d j) : M.det.natDegree ≤ ∑ j, d j := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  have h : (∏ i, M (g i) i).natDegree ≤ ∑ j, d j :=
    (natDegree_prod_le Finset.univ (fun i => M (g i) i)).trans
      (Finset.sum_le_sum (fun i _ => hM (g i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
  · rwa [hg, one_smul]
  · rwa [hg, Units.neg_smul, one_smul, natDegree_neg]

private theorem cramer_aux (M : Matrix ι ι k[X]) (b : ι → k[X]) (d : ι → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d j) (hb : ∀ i j, (b i).natDegree ≤ d j)
    (hinj : ∀ v : ι → k[X], M.mulVec v = 0 → v = 0) :
    ∃ A : k[X], A ≠ 0 ∧ A.natDegree ≤ ∑ j, d j ∧ ∃ v : ι → k[X],
      (∀ i, (v i).natDegree ≤ ∑ j, d j) ∧ M.mulVec v = A • b := by
  refine ⟨M.det, ?_, det_bound_cols M d hM, M.cramer b, ?_, M.mulVec_cramer b⟩
  · intro hz
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    exact hv (hinj v h)
  · intro r
    rw [cramer_apply]
    apply det_bound_cols
    intro i j
    by_cases h : j = r
    · subst j
      rw [updateCol_self]
      exact hb i r
    · rw [updateCol_ne h]
      exact hM i j

/-- Cramer's rule with the separate column degrees of a Sylvester matrix. -/
theorem cramer_bound_cols (M : Matrix ι ι k[X]) (b : ι → k[X]) (d : ι → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d j) (hb : ∀ i, (b i).natDegree ≤ 0)
    (hinj : ∀ v : ι → k[X], M.mulVec v = 0 → v = 0) :
    ∃ A : k[X], A ≠ 0 ∧ A.natDegree ≤ ∑ j, d j ∧ ∃ v : ι → k[X],
      (∀ i, (v i).natDegree ≤ ∑ j, d j) ∧ M.mulVec v = A • b :=
  cramer_aux M b d hM (fun i _ => (hb i).trans (Nat.zero_le _)) hinj

theorem cramer_bound (M : Matrix ι ι k[X]) (b : ι → k[X]) (d : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d) (hb : ∀ i, (b i).natDegree ≤ d)
    (hinj : ∀ v : ι → k[X], M.mulVec v = 0 → v = 0) :
    ∃ A : k[X], A ≠ 0 ∧ A.natDegree ≤ Fintype.card ι * d ∧ ∃ v : ι → k[X],
      (∀ i, (v i).natDegree ≤ Fintype.card ι * d) ∧ M.mulVec v = A • b := by
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    cramer_aux M b (fun _ => d) hM (fun i _ => hb i) hinj

end Buchi.S11
