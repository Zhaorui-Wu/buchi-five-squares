import FinalCharge

/-! §9. Pay for old rows at the worst unit cost and combine the two
budgets without adding costs from alternative summands. -/
open Polynomial
namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime]

def rawFamily (f : MvPolynomial (Increments 21) k) (d : ℕ) : Set (PairSlots k 21) :=
  {g | ∃ e, Finsupp.weight (rawWt p) e ≤ d ∧ (pairShift k 21 p f).coeff e = g}

omit [Fact p.Prime] in
theorem wt_le_three_raw (e : Increments 21 →₀ ℕ) :
    wt p e ≤ 3 * Finsupp.weight (rawWt p) e := by
  rw [wt, Finsupp.weight_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [smul_eq_mul, mul_comm (e i), ← mul_assoc]
  apply Nat.mul_le_mul_right
  unfold cost rawWt
  split <;> omega

theorem raw_paid (f : MvPolynomial (Increments 21) k) (lam : ℕ) :
    ∀ g ∈ rawFamily p f ((lam+2)*p^21), g ∈ paid p f (3*(lam+2)*p^21) := by
  rintro _ ⟨e,he,rfl⟩
  apply AddSubgroup.subset_closure
  refine ⟨e, ?_, rfl⟩
  rw [mul_assoc]
  exact (wt_le_three_raw p e).trans (Nat.mul_le_mul_left _ he)

theorem survival_budget (a lam : ℕ) (ha : reserve9 + 100 ≤ a) (hl : lam + 3 ≤ a) :
    max (3*(a-reserve9-100)+reserve9+135) (3*(lam+2)+3) ≤ 3*a := by
  apply max_le <;> omega

theorem ordinary_weaken (c : k[X][X]) (f : MvPolynomial (Increments 21) k)
    {n m d d' : ℕ} (hn : n ≤ m) (hd : d ≤ d')
    (h : OrdinaryRelation p c (charged p f n) d) :
    OrdinaryRelation p c (charged p f m) d' := by
  obtain ⟨A,hA,da,ha⟩ := h
  refine ⟨A,hA,fun i hi => (da i hi).trans hd,
    bounded_weaken ?_ (Nat.mul_le_mul_right _ hd) ha⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hi.trans hn,rfl⟩

#print axioms raw_paid
#print axioms survival_budget
#print axioms ordinary_weaken
end
end Buchi.S9
