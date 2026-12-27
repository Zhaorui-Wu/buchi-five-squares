import FlowRees

open MvPolynomial
open scoped Ring
namespace Buchi.S7
noncomputable section
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 R

/-- Formal expressions whose constants are fixed in degree zero.
    Using an expression bound avoids assuming a grading on the Witt ring. -/
private inductive ExprDeg (σ : R →+* Polynomial R) :
    ℕ → MvPolynomial FlowVar W → Prop
  | scalar {r : W} : FlowDeg σ 0 r → ExprDeg σ 0 (C r)
  | var (j : FlowVar) : ExprDeg σ 1 (X j)
  | sum {d : ℕ} {f g : MvPolynomial FlowVar W} :
      ExprDeg σ d f → ExprDeg σ d g → ExprDeg σ d (f+g)
  | mul {d e : ℕ} {f g : MvPolynomial FlowVar W} :
      ExprDeg σ d f → ExprDeg σ e g → ExprDeg σ (d+e) (f*g)
  | mono {d e : ℕ} {f : MvPolynomial FlowVar W} :
      ExprDeg σ d f → d ≤ e → ExprDeg σ e f

variable {σ : R →+* Polynomial R} {d : ℕ}
    {f : MvPolynomial FlowVar (TruncatedWittVector p 22 R)}

private theorem expr_eval (h : ExprDeg σ d f) (u : FlowVar → W)
    (hu : ∀ j, FlowDeg σ 1 (u j)) : FlowDeg σ d (eval u f) := by
  induction h with
  | scalar h => rw [eval_C]; exact h
  | var j => rw [eval_X]; exact hu j
  | sum _ _ hf hg => rw [map_add]; exact hf.add hg
  | mul _ _ hf hg => rw [map_mul]; exact hf.mul hg
  | mono _ he hf => exact hf.mono he

private theorem expr_zero (d : ℕ) : ExprDeg σ d (0 : MvPolynomial FlowVar W) := by
  rw [← map_zero (C (σ := FlowVar) (R := W))]
  exact (ExprDeg.scalar (FlowDeg.zero σ 0)).mono (Nat.zero_le _)

private theorem expr_prod (s : Finset (Fin 5)) :
    ExprDeg σ s.card (∏ j ∈ s, rootVar W j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Finset.prod_empty,← map_one (C (σ := FlowVar) (R := W))]
    exact ExprDeg.scalar (FlowDeg.one σ)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Nat.add_comm]
    exact (ExprDeg.var _).mul ih

private theorem expr_velocity (hu : IsUnit (2 : W)) (j : FlowVar) :
    ExprDeg σ (1+4) (velocity W j) := by
  have hd (s : Finset (Fin 5)) : s.card ≤ 1+4 := by
    simpa using Finset.card_le_univ s
  rcases j with _|(_|i)
  · rw [velocity]; exact expr_zero _
  · rw [velocity]
    exact (expr_prod _).mono (hd _)
  · have hc : FlowDeg σ 0 ((2 : W)⁻¹ʳ) := by
      simpa using FlowDeg.invNat σ 2 (by simpa using hu : IsUnit ((2 : ℕ) : W))
    rw [velocity]
    exact ((ExprDeg.scalar (hc.mul (FlowDeg.nat σ i.val))).mul (expr_prod _)).mono
      (by simpa using hd (positive.erase i))

private theorem expr_der (hu : IsUnit (2 : W)) (h : ExprDeg σ d f) :
    ExprDeg σ (d+4) (flowD W f) := by
  induction h with
  | scalar _ => rw [derivation_C]; exact expr_zero _
  | var j => rw [flowD_X]; exact expr_velocity hu j
  | sum _ _ hf hg => rw [map_add]; exact hf.sum hg
  | mul hf hg hf' hg' =>
    rw [Derivation.leibniz,smul_eq_mul]
    exact ((hf.mul hg').mono (by omega)).sum ((hg.mul hf').mono (by omega))
  | mono _ he hf => exact hf.mono (by omega)

private theorem expr_iter (hu : IsUnit (2 : W)) (j : FlowVar) (m : ℕ) :
    ExprDeg σ (1+4*m) ((flowD W)^[m] (X j)) := by
  induction m with
  | zero => exact ExprDeg.var j
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (expr_der hu ih).mono (by omega)

variable [CharP R p]

theorem flowAt_degree (hp : 21 < p) {T S : W} {Y : Fin 5 → W} {ξ : W}
    (hT : FlowDeg σ 1 T) (hS : FlowDeg σ 1 S) (hY : ∀ i, FlowDeg σ 1 (Y i))
    (hξ : FlowDeg σ 0 ξ) (j : FlowVar) :
    FlowDeg σ 85 (flowAt T S Y ξ j) := by
  have hu : IsUnit (2 : W) := by
    simpa [Nat.factorial] using factorial_unit22 p R hp 2 (by decide)
  have hh (z : FlowVar) : FlowDeg σ 1 (flowPoint T S Y z) := by
    rcases z with _|(_|i)
    · exact hT
    · exact hS
    · exact hY i
  unfold flowAt flow
  apply FlowDeg.sum
  intro m hm
  have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact (((FlowDeg.invNat σ _ (factorial_unit22 p R hp m hm')).mul
    (expr_eval (expr_iter hu j m) _ hh)).mul_const (hξ.pow_const m)).mono (by omega)

#print axioms flowAt_degree
end
end Buchi.S7
