import FirstFinite
import WitnessRows

open Polynomial
namespace Buchi.S9

variable {k J : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21
local notation "R₉" => BuchiS8.R

/-- First contraction → (9.2) → (9.3) → finite vertical generators.
    No separate assumptions on a reduced leading row, on a quotient's
    degree or on nondivisibility after setting z=1. -/
theorem witness_finite (hp : R₉ ^ 22 < p) (z : ℕ)
    (f : MvPolynomial (Increments 21) k)
    (F : k[X][X]) (hl : 0 < F.natDegree) (hf : Prime F)
    (df : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ R₉)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 2 * R₉ * P₉)
    (H : BoxSlots k 21) (c : ℕ) (U : J → BoxSlots k 21) (u : J → ℕ)
    (α : J → Increments 21 →₀ ℕ) (n : ℕ)
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous (hWeight p) H c)
    (hCF : flattenPair k 21 H = MvPolynomial.C (F.map MvPolynomial.C))
    (hU : ∀ i, flattenPair k 21 (U i) = (pairShift k 21 p f).coeff (α i))
    (hα : ∀ i, wt p (α i) ≤ z * P₉)
    (hw : Witness (hWeight p) (retained 21) H c U u n)
    (hn : n ≤ 2 * R₉ * P₉) :
    let C₀ := groundPower p 21 F
    let Cstar : (Slots k 21)[X] := (curveStar P₉ C₀).map MvPolynomial.C
    Prime Cstar ∧ ∃ (G : (Slots k 21)[X]) (B W : PairSlots k 21), ¬ Cstar ∣ G ∧
      MvPolynomial.C (expand _ P₉ G) = B + MvPolynomial.C (expand _ P₉ Cstar) * W ∧
      (pairScale k 21 p (MvPolynomial.C (expand _ P₉ G))).natDegree ≤ 5 * R₉ * P₉ ∧
      B ∈ bounded (pairScale k 21 p)
        (derived (wittShift (Slots k 21) 21 p) (charged p f (z*P₉)) (P₉-1))
        ((P₉-1)*R₉ + 4 * R₉ * P₉) ∧
      (pairScale k 21 p W).natDegree ≤ 4 * R₉ * P₉ - (P₉-1) ∧
      CurveJets p C₀ G := by
  obtain ⟨s,A,hne,hfree,hd⟩ := witness_rows p f _ (prime_free 21 F hf) H c U u α n
    hC hc hCF hU hw
  exact first_finite p hp z f s α A F hl hf df hdeg (fun i _ => hα i)
    hne hfree (fun i hi => (hd i hi).trans ((Nat.sub_le _ _).trans hn))

#print axioms witness_finite
end Buchi.S9
