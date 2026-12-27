import FirstCoeff
import FirstLow
import FirstCone
import FirstMix
import FirstRawFinal

open scoped Polynomial
open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {k J : Type} [Field k] (p : ℕ) [Fact p.Prime]
local notation "D₁" => 44 * BuchiS8.A * p^21

set_option maxHeartbeats 500000
theorem prepare_first (f : MvPolynomial (Increments 21) k) (z : ℕ)
    (α : J → Increments 21 →₀ ℕ) (hα : ∀ j, wt p (α j) ≤ z*p^21)
    (hf : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ D₁) :
    ∃ (U : ChargedIndex p (z+reserve9) → BoxSlots k 21)
      (u : ChargedIndex p (z+reserve9) → ℕ) (Q : J → MvPolynomial (Fin 21) (BoxSlots k 21)),
    (∀ i : ChargedIndex p (z+reserve9), flattenPair k 21 (U i) = (pairShift k 21 p f).coeff i.val) ∧
    (∀ i : ChargedIndex p (z+reserve9), IsWeightedHomogeneous (hWeight p) (U i) (u i)) ∧
    (∀ j : J, ∀ b : Fin 21 →₀ ℕ, b ∈ (Q j).support → ∀ i ∈ ((Q j).coeff b).support,
    Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b = D₁) ∧
    (∀ (j : J) (b : Fin 21 →₀ ℕ), flattenPair k 21 ((Q j).coeff b) =
    (Iterated.twice k 21 p f).coeff (Iterated.jointIndex (α j) b)) ∧
    (∀ (j : J) (b : Fin 21 →₀ ℕ), Finsupp.weight (rawSide p) b ≤ reserve9*p^21 →
    (Q j).coeff b ∈ Ideal.span (Set.range U)) := by
  obtain ⟨U,u,hU,hu,hl⟩ := first_low_family p f z D₁ hf
  choose Q hq hflat using fun j => first_rows_exist p f (α j) D₁ hf
  refine ⟨U,u,Q,hU,hu,hq,hflat,?_⟩
  intro j b hb
  apply hl ⟨α j,hα j⟩ b hb _ _ (hflat j b)
  intro i hi
  have hm := mem_support_iff.mpr hi
  have h : b ∈ (Q j).support := mem_support_iff.mpr (support_nonempty.mp ⟨i,hm⟩)
  exact Nat.eq_sub_of_add_eq (hq j b h i hm)

#print axioms prepare_first
end
end Buchi.S9
