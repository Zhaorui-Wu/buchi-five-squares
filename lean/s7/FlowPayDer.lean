import FlowCone
import FirstNullTranslate

open MvPolynomial
open scoped Ring
namespace Buchi.S7
noncomputable section
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 R
attribute [local irreducible] FlowPay FlowCredit

private def flowRate : FlowVar → ℕ
  | some (some _) => 1
  | _ => 2

/-- Root variables cost one; the two plane variables cost two. -/
private inductive MassExpr (σ : R →+* Polynomial (Polynomial R)) :
    ℕ → MvPolynomial FlowVar W → Prop
  | scalar {r : W} : FlowPay σ 0 r → MassExpr σ 0 (C r)
  | var (j : FlowVar) : MassExpr σ (flowRate j) (X j)
  | sum {d : ℕ} {f g : MvPolynomial FlowVar W} :
      MassExpr σ d f → MassExpr σ d g → MassExpr σ d (f+g)
  | mul {d e : ℕ} {f g : MvPolynomial FlowVar W} :
      MassExpr σ d f → MassExpr σ e g → MassExpr σ (d+e) (f*g)
  | mono {d e : ℕ} {f : MvPolynomial FlowVar W} :
      MassExpr σ d f → d ≤ e → MassExpr σ e f

variable {σ : R →+* Polynomial (Polynomial R)} {d : ℕ}
    {f : MvPolynomial FlowVar (TruncatedWittVector p 22 R)}

private theorem expr_eval (h : MassExpr σ d f) (u : FlowVar → W)
    (hu : ∀ j, FlowPay σ (flowRate j) (u j)) : FlowPay σ d (eval u f) := by
  induction h with
  | scalar h => rw [eval_C]; exact h
  | var j => rw [eval_X]; exact hu j
  | sum _ _ hf hg => rw [map_add]; exact hf.add hg
  | mul _ _ hf hg => rw [map_mul]; exact hf.mul hg
  | mono _ he hf => exact hf.mono he

private theorem expr_zero (d : ℕ) : MassExpr σ d (0 : MvPolynomial FlowVar W) := by
  rw [← map_zero (C (σ := FlowVar) (R := W))]
  exact (MassExpr.scalar (FlowPay.zero σ 0)).mono (Nat.zero_le _)

private theorem expr_prod (s : Finset (Fin 5)) :
    MassExpr σ s.card (∏ j ∈ s, rootVar W j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Finset.prod_empty,← map_one (C (σ := FlowVar) (R := W))]
    exact MassExpr.scalar (FlowPay.one σ)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Nat.add_comm]
    exact (MassExpr.var (some (some i))).mul ih

private theorem expr_velocity (hu : IsUnit (2 : W)) (j : FlowVar) :
    MassExpr σ (flowRate j+2) (velocity W j) := by
  rcases j with _|(_|i)
  · rw [velocity]; exact expr_zero _
  · rw [velocity]
    exact (expr_prod _).mono (by simp [flowRate,positive,Finset.card_erase_of_mem])
  · by_cases hi : i = 0
    · subst i; simp only [velocity,Fin.val_zero,Nat.cast_zero,mul_zero,map_zero,zero_mul]; exact expr_zero _
    have he : (positive.erase i).card ≤ 3 := by
      have hm : i ∈ positive := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hm]
      simp [positive,Finset.card_erase_of_mem]
    have hc : FlowPay σ 0 ((2 : W)⁻¹ʳ) := by
      simpa using FlowPay.invNat σ 2 (by simpa using hu : IsUnit ((2 : ℕ) : W))
    rw [velocity]
    have hn := FlowPay.nat (p := p) σ i.val
    have hm := FlowPay.mul hc hn
    exact ((MassExpr.scalar hm).mul (expr_prod _)).mono
      (by simpa [flowRate] using he)

private theorem expr_der (hu : IsUnit (2 : W)) (h : MassExpr σ d f) :
    MassExpr σ (d+2) (flowD W f) := by
  induction h with
  | scalar _ => rw [derivation_C]; exact expr_zero _
  | var j => rw [flowD_X]; exact expr_velocity hu j
  | sum _ _ hf hg => rw [map_add]; exact hf.sum hg
  | mul hf hg hf' hg' =>
    rw [Derivation.leibniz,smul_eq_mul]
    exact ((hf.mul hg').mono (by omega)).sum ((hg.mul hf').mono (by omega))
  | mono _ he hf => exact hf.mono (by omega)

private theorem expr_iter (hu : IsUnit (2 : W)) (j : FlowVar) (m : ℕ) :
    MassExpr σ (flowRate j+2*m) ((flowD W)^[m] (X j)) := by
  induction m with
  | zero => exact MassExpr.var j
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (expr_der hu ih).mono (by omega)

variable [CharP R p]

theorem flowAt_pay (hp : 21 < p) {T S : W} {Y : Fin 5 → W} {ξ : W}
    (hT : FlowPay σ 2 T) (hS : FlowPay σ 2 S) (hY : ∀ i, FlowPay σ 1 (Y i))
    (hξ : FlowCredit σ 2 ξ) :
    FlowPay σ 2 (flowAt T S Y ξ (some none)) := by
  have hu : IsUnit (2 : W) := by
    simpa [Nat.factorial] using factorial_unit22 p R hp 2 (by decide)
  have hh (z : FlowVar) : FlowPay σ (flowRate z) (flowPoint T S Y z) := by
    rcases z with _|(_|i)
    · exact hT
    · exact hS
    · exact hY i
  unfold flowAt flow
  apply FlowPay.sum
  intro m hm
  have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  apply FlowPay.credit _ (hξ.pow m)
  exact ((FlowPay.invNat σ _ (factorial_unit22 p R hp m hm')).mul
    (expr_eval (expr_iter hu (some none) m) _ hh)).mono (by simp [flowRate])

omit [CharP R p] in
theorem flowW_pay {T S : W} (hT : FlowPay σ 2 T) (hS : FlowPay σ 2 S) (j : Fin 5) :
    FlowPay σ (2+6) (flowW T S j) := by
  have hm (i : Fin 5) : FlowPay σ 2 (flowMark T S i) := by
    have hc := FlowPay.nat (p := p) σ i.val
    rw [flowMark,pow_two]
    have hs' := FlowPay.mul hc hS
    have hi := FlowPay.mul hc hc
    exact FlowPay.add (FlowPay.add hT hs') (FlowPay.mono hi (by decide))
  exact (FlowPay.prod (Finset.univ.erase j) (flowMark T S) hm).mono
    (by simp [Finset.card_erase_of_mem])

#print axioms flowAt_pay

open Buchi.S9

private theorem cone_pow {A : Type} [CommRing A]
    {z : Polynomial (Polynomial A)} {n : ℕ}
    (hz : Polynomial.X ^ n * z ∈ flowCone A) (m : ℕ) :
    Polynomial.X ^ (m*n) * z^m ∈ flowCone A := by
  rw [Nat.mul_comm,pow_mul,← mul_pow]
  exact Subring.pow_mem _ hz _

private theorem cone_prod {A : Type} [CommRing A] (s : Finset Slot)
    (z : Slot → Polynomial (Polynomial A)) (n : Slot → ℕ)
    (hz : ∀ i, Polynomial.X ^ n i * z i ∈ flowCone A) :
    Polynomial.X ^ (∑ i ∈ s, n i) * ∏ i ∈ s, z i ∈ flowCone A := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Subring.prod_mem _ (fun i _ => hz i)

omit [CharP R p] in
theorem flowPay_slot {k : Type} [Field k] {T S : W} (hT : FlowPay σ 2 T) (hS : FlowPay σ 2 S)
    (φ : k →+* R) (hc : ∀ a, σ (φ a) ∈ flowCone R)
    (g : MvPolynomial Slot k) (n : ℕ)
    (hd : ∀ a ∈ g.support, Finsupp.weight (rawWt p) a ≤ n) :
    Polynomial.X ^ (2*n) * σ (slotPoint φ T S g) ∈ flowCone R := by
  rw [g.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Subring.sum_mem
  intro a ha
  refine flowCone_pay ?_ (Nat.mul_le_mul_left 2 (hd a ha))
  rw [slotPoint,eval₂Hom_monomial,map_mul,mul_left_comm]
  apply Subring.mul_mem _ (hc _)
  rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.prod,Finset.mul_sum,map_prod]
  apply cone_prod
  intro i
  rw [smul_eq_mul,mul_left_comm,map_pow]
  apply cone_pow
  split
  · exact FlowPay.iff.mp hS i.2
  · exact FlowPay.iff.mp hT i.2

#print axioms flowPay_slot
end
end Buchi.S7
