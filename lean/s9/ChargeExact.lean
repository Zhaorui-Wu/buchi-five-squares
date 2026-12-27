import FirstCut
import IteratedRaw
import IntegerSum

namespace Buchi.S9.Iterated
open MvPolynomial
noncomputable section

variable (p : ℕ) [Fact p.Prime] {k : Type} [CommRing k] {m : ℕ}

/-- The same integer coefficients give exact raw-degree matching and
    a one-sided charge bound; the latter need not be an equality. -/
theorem charge_exact (f : MvPolynomial (Increments m) k) (b : Both m →₀ ℕ)
    (n : ℕ) (hb : Finsupp.weight (bothCost p) b ≤ n) :
    (twice k m p f).coeff b =
      ∑ i ∈ (pairShift k m p f).support with
        wt p (i : Increments m →₀ ℕ) ≤ n ∧ Finsupp.weight (rawWt p) i =
          Finsupp.weight (fun j : Both m => rawWt p j.2) b,
        (pairShift k m p f).coeff i * (mult p i b : PairSlots k m) := by
  classical
  rw [twice_eq,RingHom.comp_apply,integer_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  · rename_i h
    have hz : mult p i b = 0 := by
      by_contra hne
      exact h ⟨(mult_charge p i b hne).trans hb,raw_match p i b hne⟩
    simp [hz]

/-- Specialize to the 21 positive slots of the second increment. -/
theorem first_exact (f : MvPolynomial (Increments 21) k)
    {a : Increments 21 →₀ ℕ} {b : Fin 21 →₀ ℕ} {z : ℕ}
    (ha : wt p a ≤ z * p^21)
    (hb : Finsupp.weight (rawSide p) b ≤ reserve9 * p^21) :
    let e := jointIndex a b
    (twice k 21 p f).coeff e =
      ∑ i ∈ (pairShift k 21 p f).support with
        wt p (i : Increments 21 →₀ ℕ) ≤ (z + reserve9) * p^21 ∧ Finsupp.weight (rawWt p) i =
          Finsupp.weight (fun j : Both 21 => rawWt p j.2) e,
        (pairShift k 21 p f).coeff i * (mult p i e : PairSlots k 21) := by
  intro e
  apply charge_exact
  rw [show e = jointIndex a b from rfl, joint_weight, add_mul]
  exact Nat.add_le_add ha hb

#print axioms first_exact
end
end Buchi.S9.Iterated
