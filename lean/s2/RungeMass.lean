import BoundaryFactors
import ProjectionFactor
import SingularBudgetDet
import MordellReturnWindow

/-! The top layer cannot have larger mass than the original equation.
For each of its integral divisors, apply the same Kronecker substitution
and Mahler measure estimate as for the plane projection. -/

open MvPolynomial Buchi.S3.Param Buchi.S4 Buchi.S4.Window
open scoped Classical
namespace Buchi.S2
noncomputable section

variable {F : Binary} {l : ℝ}

private theorem runge_source (hd : F.totalDegree ≤ B) (hc : 1 + coeffLogSup F ≤ l) :
    1 ≤ l ∧ coeffMass F ≤ Real.exp (((B:ℝ)+1)^2 + l) := by
  obtain ⟨hl,hm⟩ := Singular.source_mass F B l hd hc
  rw [Real.exp_add]
  refine ⟨hl,hm.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    (Real.exp_pos _).le)⟩
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

private theorem runge_absorb (hl : 1 ≤ l) :
    3 * ((B:ℝ)+1)^2 + l ≤ (B:ℝ)^5*l := by
  have h : 3 * ((B:ℝ)+1)^2 + 1 ≤ (B:ℝ)^5 := by
    exact_mod_cast (by decide +kernel : 3 * (B+1)^2 + 1 ≤ B^5)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  rw [add_mul,one_mul]
  exact add_le_add_left (le_mul_of_one_le_right (by positivity) hl) _

theorem runge_mass_self (hd : F.totalDegree ≤ B) (hc : 1 + coeffLogSup F ≤ l) :
    coeffMass F ≤ Real.exp ((B:ℝ)^5*l) := by
  obtain ⟨hl,hm⟩ := runge_source hd hc
  exact hm.trans (Real.exp_le_exp.mpr ((by linarith only [sq_nonneg ((B:ℝ)+1)] :
    ((B:ℝ)+1)^2 + l ≤ 3 * ((B:ℝ)+1)^2 + l).trans (runge_absorb hl)))

theorem runge_top_ne (hp : 0 < F.degreeOf 0) : BoundaryFactors.top F ≠ 0 := by
  have hf : F ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨e,he,ht⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr hf)
    (fun e => e.degree)
  apply support_nonempty.mp
  rw [BoundaryFactors.top,support_homogeneousComponent]
  exact ⟨e,Finset.mem_filter.mpr ⟨he,ht.symm⟩⟩

theorem runge_mass (hp : 0 < F.degreeOf 0) (hd : F.totalDegree ≤ B)
    (hc : 1 + coeffLogSup F ≤ l) (G : Binary) (hg : G ∣ BoundaryFactors.top F) :
    coeffMass G ≤ Real.exp ((B:ℝ)^5*l) := by
  obtain ⟨hl,hm⟩ := runge_source hd hc
  have htop : coeffMass (BoundaryFactors.top F) ≤ coeffMass F := by
    refine le_trans ?_ (coeffMass_on F (BoundaryFactors.top F).support)
    apply Finset.sum_le_sum
    intro e _
    rw [BoundaryFactors.top,coeff_homogeneousComponent]
    split <;> simp
  have hn := runge_top_ne hp
  have ht := ((homogeneousComponent_isHomogeneous F.totalDegree F).totalDegree_le).trans hd
  obtain ⟨Q,hq⟩ := hg
  have hdg : G.totalDegree ≤ B := by
    change (BoundaryFactors.top F).totalDegree ≤ B at ht
    rw [hq] at hn ht
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
    exact (Nat.le_add_right _ _).trans ht
  let E := ((B:ℝ)+1)^2
  have he (e : Fin 2 →₀ ℕ) : |(G.coeff e:ℝ)| ≤ Real.exp (E + (E + l)) := by
    have h := ProjectionFactor.factor_bound hq hn ht (htop.trans hm) e
    rw [Real.log_exp] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hs : E * Real.log 2 ≤ E :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith only [Real.log_two_lt_d9])
    exact add_le_add_left hs _
  refine le_trans (b := ∑ _ ∈ G.support, Real.exp (E + (E + l)))
    (Finset.sum_le_sum (fun e _ => he e)) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : (G.support.card:ℝ) ≤ E := by unfold E; exact_mod_cast window_card G B hdg
  have hE := hcard.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (le_trans (by unfold E; linarith only :
    E + (E + (E + l)) ≤ 3 * ((B:ℝ)+1)^2 + l) (runge_absorb hl))

#print axioms runge_mass
#print axioms runge_mass_self
end
end Buchi.S2
