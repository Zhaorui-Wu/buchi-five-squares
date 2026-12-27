import ClearedSurvival
import OldFactor
import PaidShift

open Polynomial
namespace Buchi.S9

private theorem old_paid_budget {R A : ℕ} (hr : 2 ≤ R) (ha : 2*A ≤ R) :
    R^24 + 2*A ≤ R^27 := by
  calc
    _ ≤ R^24 + R^24 := Nat.add_le_add_left (ha.trans (Nat.le_self_pow (by decide) _)) _
    _ = 2 * R^24 := (two_mul _).symm
    _ ≤ R * R^24 := Nat.mul_le_mul_right _ hr
    _ = R^25 := by rw [← pow_succ']
    _ ≤ R^27 := Nat.pow_le_pow_right (by omega) (by decide)

local notation "R₉" => BuchiS8.R

/-- Absence of a charged ordinary relation forces C to divide the old
relation. Its strict degree bound therefore holds for C itself. -/
theorem old_survival (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (f : MvPolynomial (Increments 21) k)
    (hd : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 2*BuchiS8.A*p^21)
    (a : ℕ) (C B : k[X][X]) (hb : B ≠ 0)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i < R₉)
    {o : Set (PairSlots k 21)}
    (hB : planeLift k p (curveStar (p^21) B) ∈ bounded (pairScale k 21 p) o (R₉^24*p^21))
    (ho : ∀ g ∈ o, g ∈ paid p f (3*a*p^21))
    (ns : ¬ OrdinaryRelation p C (charged p f (3*a*p^21)) (R₉^27)) :
    ∀ i ∈ C.support, (C.coeff i).natDegree + i < R₉ := by
  have hr : 2 ≤ R₉ := by unfold BuchiS8.R; decide +kernel
  have ha : 2*BuchiS8.A ≤ R₉ := by unfold BuchiS8.A BuchiS8.R; decide +kernel
  have hdiv : C ∣ B := by
    by_contra hn
    apply ns
    refine ⟨B,hn,fun i hi => (db i hi).le.trans (Nat.le_self_pow (by decide) _), ?_⟩
    exact bounded_weaken (Set.Subset.refl _) (by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (old_paid_budget hr ha)) (paid_bounded p f ho hd hB)
  have dc := plane_factor_degree (R := R₉-1) hb hdiv
    (fun i hi => Nat.le_sub_one_of_lt (db i hi))
  exact fun i hi => (dc i hi).trans_lt (Nat.sub_lt (lt_of_lt_of_le (by decide) hr) Nat.one_pos)

#print axioms old_survival
end Buchi.S9
