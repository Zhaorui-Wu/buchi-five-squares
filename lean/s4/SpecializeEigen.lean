import Mathlib
open Polynomial Matrix
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- A finite set of generators suffices. No basis, separability or
nonvanishing of the generators in every fiber is needed. -/
theorem monicFromMultiplication (a f : F) (M : Matrix (Fin n) (Fin n) (Polynomial k))
    (v : Fin n → F) (hv : ∃ i, v i ≠ 0)
    (h : ∀ i, f * v i = ∑ j, Polynomial.aeval a (M i j) * v j) :
    f^n + ∑ j : Fin n, Polynomial.aeval a (M.charpoly.coeff j.val) * f^j.val = 0 := by
  let φ := (Polynomial.aeval a (R := k)).toRingHom
  obtain ⟨i,hi⟩ := hv
  have hker : (Matrix.scalar (Fin n) f - M.map φ) *ᵥ v = 0 := by
    rw [sub_mulVec,sub_eq_zero,Matrix.scalar_apply]
    ext j
    rw [mulVec_diagonal]
    exact h j
  have he := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker
    (mem_nonZeroDivisors_of_ne_zero hi)
  rw [← Matrix.eval_charpoly,Matrix.charpoly_map] at he
  have hm := M.charpoly_monic.as_sum
  rw [M.charpoly_natDegree_eq_dim,Fintype.card_fin] at hm
  rw [hm, ← Fin.sum_univ_eq_sum_range] at he
  simpa [φ,Polynomial.map_sum,eval_finsetSum] using he

theorem degreeDet {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial k)) {d : ℕ} (hd : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h : (∏ i, M (σ i) i).natDegree ≤ Fintype.card ι * d := by
    apply (natDegree_prod_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simpa [hs] using h

theorem degreeCharpoly (M : Matrix (Fin n) (Fin n) (Polynomial k))
    {d : ℕ} (hd : ∀ i j, (M i j).natDegree ≤ d) (j : Fin n) :
    (M.charpoly.coeff j.val).natDegree ≤ (n-j.val) * d := by
  have h := M.charpoly_coeff_eq_sum_minors (n-j.val) (by simp)
  rw [Fintype.card_fin,Nat.sub_sub_self j.isLt.le] at h
  rw [h]
  apply (natDegree_mul_le_of_le (show ((-1:Polynomial k)^(n-j.val)).natDegree ≤ 0 from
    (natDegree_pow_le_of_le _ (by simp : (-1:Polynomial k).natDegree ≤ 0)).trans
      (by simp)) (n := (n-j.val) * d) ?_).trans (by simp)
  apply natDegree_sum_le_of_forall_le
  intro s hs
  simpa [(Finset.mem_powersetCard.mp hs).2] using
    degreeDet (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n))
      (fun i j => hd i.val j.val)

#print axioms degreeCharpoly
#print axioms monicFromMultiplication
end Buchi.S4
