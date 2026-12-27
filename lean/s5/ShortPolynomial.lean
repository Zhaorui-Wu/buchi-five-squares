import ShortReturn

open Buchi.S4.Window MvPolynomial
namespace Buchi.S5.Input
noncomputable section

variable {d : ℕ} {Y : Roots} {H : ℕ}
local notation "Rect" => Fin (d+1) × Fin (d+1)

private def exponentPair (m : Rect) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m.1.val + Finsupp.single 1 m.2.val

private theorem exponentPair_inj : Function.Injective (exponentPair (d := d)) := by
  intro m n h
  apply Prod.ext
  · apply Fin.ext
    simpa [exponentPair] using DFunLike.congr_fun h 0
  · apply Fin.ext
    simpa [exponentPair] using DFunLike.congr_fun h 1

private def rectPoly (Q : Fin (d+1) → Fin (d+1) → ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m : Rect, monomial (exponentPair m) (Q m.1 m.2)

private theorem rect_coeff (Q : Fin (d+1) → Fin (d+1) → ℤ) (m : Rect) :
    (rectPoly Q).coeff (exponentPair m) = Q m.1 m.2 := by
  rw [rectPoly, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro n _ hn
    exact (coeff_monomial _ _ _).trans
      (ite_eq_right_iff.mpr (fun h => (hn (exponentPair_inj h)).elim))
  · simp

private theorem rect_degree (Q : Fin (d+1) → Fin (d+1) → ℤ) :
    (rectPoly Q).totalDegree ≤ d+d := by
  refine totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  simpa [exponentPair] using Nat.add_le_add (Nat.le_of_lt_succ m.1.isLt)
    (Nat.le_of_lt_succ m.2.isLt)

private theorem rect_eval (Q : Fin (d+1) → Fin (d+1) → ℤ) (x y : ℤ) :
    eval ![x,y] (rectPoly Q) = shiftEval Q x y := by
  rw [rectPoly, map_sum, Fintype.sum_prod_type, shiftEval]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [exponentPair, mul_assoc]

private theorem rect_bound (Q : Fin (d+1) → Fin (d+1) → ℤ) (l : ℝ)
    (hc : ∀ a b, |(Q a b : ℝ)| ≤ Real.exp l) (e : Fin 2 →₀ ℕ) :
    |((rectPoly Q).coeff e : ℝ)| ≤ Real.exp l := by
  by_cases he : ∃ m : Rect, exponentPair m = e
  · obtain ⟨m,rfl⟩ := he
    rw [rect_coeff]
    exact hc _ _
  · have hz : (rectPoly Q).coeff e = 0 := by
      rw [rectPoly, coeff_sum]
      refine Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans ?_
      exact ite_eq_right_iff.mpr fun h => (he ⟨m,h⟩).elim
    simpa [hz] using (Real.exp_pos l).le

theorem polynomial_of_rect (h : Short Y H) :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ 8*M ∧
      (∀ e, |(P.coeff e : ℝ)| ≤ Real.exp (dy 194 ^ 4 * (1+4*c*Real.log H))) ∧
      eval ![T Y,S Y] P = 0 := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨rectPoly Q, ?_, (rect_degree Q).trans_eq (by ring), rect_bound Q _ hc,
    (rect_eval Q _ _).trans he⟩
  intro hz
  apply hq
  funext a b
  have h := rect_coeff Q (a,b)
  simpa [hz] using h.symm

theorem polynomial_of_four (h : T Y = 4) (hH : 100 ≤ H) :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ 8*M ∧
      (∀ e, |(P.coeff e : ℝ)| ≤ Real.exp (dy 194 ^ 4 * (1+4*c*Real.log H))) ∧
      eval ![T Y,S Y] P = 0 := by
  refine ⟨X 0 - MvPolynomial.C 4, ?_, ?_, ?_, by simp [h]⟩
  · intro hz
    have hw := congrArg (eval ![(0:ℤ),0]) hz
    norm_num at hw
  · refine (totalDegree_sub_C_le _ _).trans ?_
    rw [totalDegree_X]
    decide +kernel
  · intro e
    refine le_trans (b := (4:ℝ)) ?_ ?_
    · rw [coeff_sub, coeff_X, coeff_C]
      split_ifs <;> norm_num
    · have hc : 0 < c := inv_pos.mpr (dy_pos _)
      have hl : 0 ≤ Real.log (H:ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
      have hb : (2:ℝ) ≤ dy 194 := by
        simpa [dy] using dy_mono (by decide : 1 ≤ 194)
      have hd := pow_le_pow_left₀ (by norm_num) hb 4
      have hu := le_mul_of_one_le_right (by positivity : 0 ≤ dy 194 ^ 4)
        (le_add_of_nonneg_right (by positivity : 0 ≤ 4*c*Real.log H) (a := 1))
      apply le_trans _ (Real.add_one_le_exp _)
      linarith only [hd, hu]

theorem polynomial_of_short (h : Short Y H ∨ T Y = 4) (hH : 100 ≤ H) :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ 8*M ∧
      (∀ e, |(P.coeff e : ℝ)| ≤ Real.exp (dy 194 ^ 4 * (1+4*c*Real.log H))) ∧
      eval ![T Y,S Y] P = 0 :=
  h.elim polynomial_of_rect (fun h₄ => polynomial_of_four h₄ hH)

#print axioms polynomial_of_short
end
end Buchi.S5.Input
