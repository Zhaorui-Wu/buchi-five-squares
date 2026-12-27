import PlaneDegreeBack
import OldFactor
import PlaneShift
import FinalResidue
import RestoreMultiplicity
import RestoreBudget
import SecondBudget

open Polynomial
namespace Buchi.S9

private theorem residue_cost {R P b i : ℕ} (hr : 2 ≤ R) (hb : b ≤ R) :
    P - 1 - i + (R^24 * P + b * (R^24 * P)) ≤ (R^26 + 1) * P := by
  rw [add_mul, one_mul, add_comm (R^26 * P)]
  exact Nat.add_le_add ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
    (restore_budget hr le_rfl le_rfl hb)

section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {R : ℕ} (hr : 2 ≤ R) (c B : k[X][X]) (hc : Prime c) (dc : 0 < c.natDegree)
    (hF : Prime (curveStar (p^21) c)) (hb : B ≠ 0)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R)
    {T : Set (PairSlots k 21)}
    (hB : planeLift k p (curveStar (p^21) B) ∈ bounded (pairScale k 21 p) T (R^24 * p^21))
    (Q : k[X][X]) (L W : PairSlots k 21) (hq : ¬ curveStar (p^21) c ∣ Q)
    (he : planeLift k p Q = L + planeLift k p (curveStar (p^21) c) * W)
    (hl : L ∈ bounded (pairScale k 21 p) T (R^24 * p^21))
    (dq : (pairScale k 21 p (planeLift k p Q)).natDegree ≤ R^24 * p^21)
    (dw : (pairScale k 21 p W).natDegree ≤ R^24 * p^21)
include hr hc dc hF hb db hB hq he hl dq dw

/-- Reserve the remaining degree for expanding the translated generators
    back into derivatives of the original polynomial. -/
theorem restore_final_slack :
    ∃ A : k[X][X], ¬ c ∣ A ∧ (∀ i ∈ A.support, (A.coeff i).natDegree + i ≤ R^26 + 1) ∧
      planeLift k p (curveStar (p^21) A) ∈
        bounded (pairScale k 21 p) (derived (xPairShift k p) T (p^21-1)) ((R^26 + 1) * p^21) := by
  have hp := (Fact.out : p.Prime).pos
  have hP := pow_pos hp 21
  obtain ⟨b, hbR, V, hBV, hv, dv⟩ := old_factor hb hc dc db
  have hu : planeLift k p (curveStar (p^21) B) =
      planeLift k p (curveStar (p^21) c) ^ b * planeLift k p (curveStar (p^21) V) := by
    simp only [hBV, curveStar, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]
  have dV : (pairScale k 21 p (planeLift k p (curveStar (p^21) V))).natDegree ≤
      R^24 * p^21 := (planeLift_degree p V R dv).trans
        (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
  let U := curveStar (p^21) V * Q ^ b
  have huB : planeLift k p U ∈ bounded (pairScale k 21 p) T
      (R^24 * p^21 + b * (R^24 * p^21)) := by
    dsimp only [U]
    rw [map_mul, map_pow]
    exact restore_multiplicity he hu hl hB dq dw dV
  have hn : ¬ curveStar (p^21) c ∣ U :=
    restore_not_dvd hF (curveStar_not_dvd hP hv) hq b
  obtain ⟨i, hi, ha⟩ := exists_xResidue hP c U hn
  have hres := xResidue_bounded p 21 i hi U (planeLift k p)
    (pairScale k 21 p) (xPairShift k p) (xPair_comm k p) (xPair_C k p)
    (xPair_X k p) (planeLift_x_degree k p) huB
  have hA := bounded_weaken (Set.Subset.refl _) (residue_cost hr hbR) hres
  exact ⟨_, ha, planeLift_degree_back p hp _ _ (bounded_degree _ _ _ hA), hA⟩

/-- §9. Remove the entire old multiplicity, restore it in the ambient
    bounded relation, and extract a nonvanishing ordinary residue. -/
theorem restore_final :
    ∃ A : k[X][X], ¬ c ∣ A ∧ (∀ i ∈ A.support, (A.coeff i).natDegree + i ≤ R^27) ∧
      planeLift k p (curveStar (p^21) A) ∈
        bounded (pairScale k 21 p) (derived (xPairShift k p) T (p^21-1)) (R^27 * p^21) := by
  obtain ⟨A,ha,da,hA⟩ := restore_final_slack p hr c B hc dc hF hb db hB Q L W hq he hl dq dw
  have h : R^26 + 1 ≤ R^27 := pow_lt_pow_right₀ (show 1 < R from hr) (by decide : 26 < 27)
  exact ⟨A,ha,fun i hi => (da i hi).trans h,
    bounded_weaken (Set.Subset.refl _) (Nat.mul_le_mul_right _ h) hA⟩
end

#print axioms restore_final_slack
#print axioms restore_final
end Buchi.S9
