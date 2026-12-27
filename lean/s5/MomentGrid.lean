import Mathlib

/-! Small integral coefficients giving a nonsingular Hankel matrix (§5). -/
namespace Buchi.S5
open MvPolynomial
noncomputable section

def momentIndex {D : ℕ} (i j : Fin (D+1)) : Fin (2*D+1) :=
  ⟨i.val + j.val, by omega⟩

private theorem grid_eval {n d : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (hp : P ≠ 0) (hd : P.totalDegree ≤ d) :
    ∃ c : Fin n → ℕ, (∀ r, c r ≤ d) ∧ eval (fun r => (c r : ℤ)) P ≠ 0 := by
  let S := (Finset.range (d+1)).image (fun i : ℕ => (i:ℤ))
  have hs : S.card = d+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ)), Finset.card_range]
  by_contra! h
  refine hp (eq_zero_of_eval_zero_at_prod_finset P (fun _ => S) ?_ ?_)
  · intro i
    rw [hs]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans hd)
  · intro x hx
    have he (i : Fin n) : ∃ m : ℕ, m ≤ d ∧ (m : ℤ) = x i := by
      obtain ⟨m,hm,hx'⟩ := Finset.mem_image.mp (hx i)
      exact ⟨m, Nat.le_of_lt_succ (Finset.mem_range.mp hm), hx'⟩
    choose c hc hcx using he
    exact (congrArg (fun f => eval f P) (funext hcx)).symm.trans (h c hc)

private theorem linear_det_bound {n d : ℕ}
    (M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) ℤ))
    (h : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_smul_le (Equiv.Perm.sign σ : ℤ) _).trans ?_
  refine (totalDegree_finsetProd ..).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (σ i) i)).trans (by simp)

variable (D : ℕ) (W : Fin (2*D+1) → Fin (2*D+1) → ℤ)

private def hankel : Matrix (Fin (D+1)) (Fin (D+1)) (MvPolynomial (Fin (2*D+1)) ℤ) :=
  Matrix.of fun i j => ∑ r, X r * C (W r (momentIndex i j))

private theorem eval_hankel (c : Fin (2*D+1) → ℤ) :
    eval c (hankel D W).det =
      (Matrix.of (fun i j : Fin (D+1) => ∑ r, c r * W r (momentIndex i j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval c (∑ r, X r * C (W r (momentIndex i j))) = _
  simp

/-- Use one row of the adjugate to obtain the anti-diagonal witness over
the integers. No division by the determinant of the given family is needed. -/
private theorem hankel_ne (hW : (Matrix.of W).det ≠ 0) : (hankel D W).det ≠ 0 := by
  let A := Matrix.of W
  let r₀ : Fin (2*D+1) := ⟨D, by omega⟩
  let c := A.adjugate r₀
  let M := Matrix.of fun i j : Fin (D+1) => ∑ r, c r * W r (momentIndex i j)
  have he : M.submatrix id Fin.revPerm = A.det • (1 : Matrix (Fin (D+1)) (Fin (D+1)) ℤ) := by
    ext i j
    change (A.adjugate * A) r₀ (momentIndex i j.rev) = _
    rw [Matrix.adjugate_mul]
    have hiff : r₀ = momentIndex i j.rev ↔ i = j := by
      rw [Fin.ext_iff, Fin.ext_iff (a := i)]
      change D = i.val + (D+1-(j.val+1)) ↔ _
      omega
    simp only [Matrix.smul_apply, Matrix.one_apply, hiff]
  intro h
  have hm : M.det = 0 := by
    change (Matrix.of (fun i j : Fin (D+1) => ∑ r, c r * W r (momentIndex i j))).det = 0
    rw [← eval_hankel, h, map_zero]
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_permute', hm, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact (pow_ne_zero _ hW) hdet.symm

theorem moment_grid (hW : (Matrix.of W).det ≠ 0) :
    ∃ c : Fin (2*D+1) → ℕ, (∀ i, c i ≤ D+1) ∧
      (Matrix.of (fun i j : Fin (D+1) => ∑ r, (c r : ℤ) * W r (momentIndex i j))).det ≠ 0 := by
  have hd : (hankel D W).det.totalDegree ≤ D+1 := by
    apply linear_det_bound
    intro i j
    rw [hankel, Matrix.of_apply]
    apply totalDegree_finsetSum_le
    intro r _
    exact (totalDegree_mul ..).trans (by rw [totalDegree_X, totalDegree_C])
  obtain ⟨c,hc,h⟩ := grid_eval _ (hankel_ne D W hW) hd
  rw [eval_hankel] at h
  exact ⟨c,hc,h⟩

#print axioms moment_grid
end
end Buchi.S5
