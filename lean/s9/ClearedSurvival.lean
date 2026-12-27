import SecondConnect

/-! §9. A surviving plane curve rules out an ordinary relation once
the clearing factor has been put back. -/
open Polynomial
namespace Buchi.S9

private theorem cleared_degree {k : Type} [Field k] {U B : k[X][X]} {d e : ℕ}
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i ≤ d)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ e) :
    ∀ i ∈ (U*B).support, ((U*B).coeff i).natDegree + i ≤ d + e := by
  intro i hi
  let n := ((U*B).coeff i).natDegree
  have hn : ((U*B).coeff i).coeff n ≠ 0 :=
    leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi)
  rw [coeff_mul, finsetSum_coeff] at hn
  obtain ⟨⟨a,b⟩,hab,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hprod : U.coeff a * B.coeff b ≠ 0 := fun hz => ht (by rw [hz, coeff_zero])
  have ha := du a (mem_support_iff.mpr (left_ne_zero_of_mul hprod))
  have hb := db b (mem_support_iff.mpr (right_ne_zero_of_mul hprod))
  have he : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hle : n ≤ (U.coeff a).natDegree + (B.coeff b).natDegree :=
    (le_natDegree_of_ne_zero ht).trans natDegree_mul_le
  change n + i ≤ d + e
  omega

local notation "R₉" => BuchiS8.R

private theorem clearing_budget {R : ℕ} (hr : 2 ≤ R) : R^27 + R^27 ≤ R^28 := by
  calc
    _ = 2 * R^27 := (two_mul _).symm
    _ ≤ R * R^27 := Nat.mul_le_mul_right _ hr
    _ = R^28 := by rw [← pow_succ']

/-- Clearing multiplies the plane relation by U, a nonzero factor prime
to the survivor. The degree test is applied to the cleared product. -/
theorem cleared_survival (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (C : k[X][X]) (hc : Prime C) (f : MvPolynomial (Increments 21) k) (a : ℕ)
    (U : k[X][X]) (hu : ¬ C ∣ U)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i ≤ R₉^27) (D : Set k[X][X])
    (clear : ∀ B : k[X][X], (∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉^27) →
      planeLift k p (curveStar (p^21) B) ∈ bounded (pairScale k 21 p)
        (charged p f (3*a*p^21)) (R₉^27*p^21) → U*B ∈ D)
    (surv : ∀ B ∈ D, B ≠ 0 → (∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉^28) →
      C ∣ B) : ¬ OrdinaryRelation p C (charged p f (3*a*p^21)) (R₉^27) := by
  rintro ⟨B,hb,db,hB⟩
  have hu0 : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero C)
  have hb0 : B ≠ 0 := fun h => hb (h.symm ▸ dvd_zero C)
  have hd := clearing_budget (R := R₉) (by unfold BuchiS8.R; decide +kernel)
  have hdiv := surv (U*B) (clear B db hB) (mul_ne_zero hu0 hb0)
    (fun i hi => (cleared_degree du db i hi).trans hd)
  exact (hc.dvd_or_dvd hdiv).elim hu hb

#print axioms cleared_survival
end Buchi.S9
