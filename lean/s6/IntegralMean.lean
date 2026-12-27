import IntegralBase
import IntegralFaces

/-! §6: the signed integral in (6.6), with the finite formula (6.5) substituted. -/
noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Strips

theorem contactDomain_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (F : ι → ℝ → ℝ → ℝ)
    (hF : ∀ i, Continuous (Function.uncurry (F i))) :
    contactDomain (fun x y => ∑ i ∈ s, a i * F i x y) = ∑ i ∈ s, a i * contactDomain (F i) := by
  have inner (k : ℕ) (y : ℝ) :
      contactRow (fun x y => ∑ i ∈ s, a i * F i x y) k y =
        ∑ i ∈ s, a i * contactRow (F i) k y := by
    have hc (i : ι) : Continuous (fun t : ℝ => F i (2*t - V b) y) :=
      (hF i).comp (show Continuous (fun t : ℝ => (2*t - V b, y)) by fun_prop)
    unfold contactRow
    rw [intervalIntegral.integral_finsetSum (f := fun i t => a i * F i (2*t - V b) y)
      (fun i _ => (continuous_const.mul (hc i)).intervalIntegrable _ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, mul_left_comm]
  unfold contactDomain
  simp_rw [inner, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [intervalIntegral.integral_finsetSum (f := fun i y => a i * contactRow (F i) k y)
    (fun i _ => (contact_integrable (hF i) hk').const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

/-- Formula (6.5), at n = 22 and m = 43. -/
def jointCDF (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 22, coeff 21 i * ∑ j ∈ Finset.range 22, coeff 21 j * kernel i j x y

def marginalCDF (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 22, coeff 21 j * max (1 - (j:ℝ)*y/43) 0 ^ 42

def offAxis (i j : ℕ) (x y : ℝ) : ℝ := if i = 0 then 0 else kernel i j x y

theorem offAxis_cont (i j : ℕ) : Continuous (Function.uncurry (offAxis i j)) := by
  by_cases hi : i = 0
  · have ho : offAxis i j = fun _ _ => 0 := by funext x y; simp [offAxis, hi]
    rw [ho]
    exact continuous_const
  · have ho : offAxis i j = kernel i j := by funext x y; simp [offAxis, hi]
    rw [ho]
    exact kernel_cont i j

theorem marginal_cancel (x y : ℝ) :
    jointCDF x y - marginalCDF y =
      ∑ i ∈ Finset.range 22, coeff 21 i * ∑ j ∈ Finset.range 22, coeff 21 j * offAxis i j x y := by
  have hc : coeff 21 0 = 1 := by simp [coeff]
  have hk (j : ℕ) : kernel 0 j x y = max (1-(j:ℝ)*y/43) 0 ^ 42 := by simp [kernel]
  have hs (i j : ℕ) : offAxis (i+1) j x y = kernel (i+1) j x y := by simp [offAxis]
  have hz (j : ℕ) : offAxis 0 j x y = 0 := by simp [offAxis]
  unfold jointCDF marginalCDF
  rw [Finset.sum_range_succ' (n := 21)]
  conv_rhs => rw [Finset.sum_range_succ' (n := 21)]
  simp only [hc, hs, hz, hk, mul_zero, Finset.sum_const_zero, add_zero, one_mul, add_sub_cancel_right]

/-- The contact subtraction in (6.6) includes no marginal-only terms. -/
theorem term_domain (i j : ℕ) :
    termIntegral i j = noncontact (kernel i j) + contactDomain (offAxis i j) := by
  by_cases h : i = 0
  · subst i
    have hz : contactDomain (offAxis 0 j) = 0 := by
      simp [contactDomain, contactRow, offAxis]
    rw [hz, add_zero, termIntegral, ite_eq_left rfl]
    split
    · subst j
      exact base_normal 0 0
    · exact base_swap j
  · have ho : offAxis i j = kernel i j := by funext x y; simp [offAxis, h]
    rw [termIntegral, ite_eq_right h, base_normal, contact_normal, ho]

theorem contactDomain_neg (F : ℝ → ℝ → ℝ) :
    contactDomain (fun x y => -F x y) = -contactDomain F := by
  simp [contactDomain, contactRow, intervalIntegral.integral_neg, Finset.sum_neg_distrib]

def paperMean : ℝ := noncontact jointCDF -
    contactDomain (fun x y => marginalCDF y - jointCDF x y)

theorem continuous_combination {F : ℕ → ℝ → ℝ → ℝ}
    (hF : ∀ i, Continuous (Function.uncurry (F i))) :
    Continuous (Function.uncurry (fun x y => ∑ j ∈ Finset.range 22, coeff 21 j * F j x y)) := by
  unfold Function.uncurry
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (hF i)

theorem paperMean_eq : paperMean = gapIntegral := by
  have hsub (x y : ℝ) : marginalCDF y - jointCDF x y =
      -(∑ i ∈ Finset.range 22, coeff 21 i *
          ∑ j ∈ Finset.range 22, coeff 21 j * offAxis i j x y) := by
    rw [← marginal_cancel, neg_sub]
  unfold paperMean
  simp_rw [hsub]
  rw [contactDomain_neg, sub_neg_eq_add]
  unfold jointCDF gapIntegral
  rw [noncontact_sum (Finset.range 22) (coeff 21)
      (fun i x y => ∑ j ∈ Finset.range 22, coeff 21 j * kernel i j x y)
      (fun i => continuous_combination (kernel_cont i)),
    contactDomain_sum (Finset.range 22) (coeff 21)
      (fun i x y => ∑ j ∈ Finset.range 22, coeff 21 j * offAxis i j x y)
      (fun i => continuous_combination (offAxis_cont i)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [noncontact_sum _ _ _ (kernel_cont i), contactDomain_sum _ _ _ (offAxis_cont i),
    ← mul_add, ← Finset.sum_add_distrib]
  simp only [term_domain, mul_add]

theorem paper_mean_lower : (2762969 : ℝ) / 10^9 ≤ paperMean :=
  paperMean_eq.symm ▸ integral_mean

theorem paper_remaining :
    (304220 : ℝ) / 10^9 < paperMean - (tNum : ℝ) / tDen - (eNum : ℝ) / eDen :=
  paperMean_eq.symm ▸ integral_remaining

#print axioms paper_mean_lower
#print axioms paper_remaining

/-- Original cutoffs z_i and R(r) of (6.6), including the nonpositive cases. -/
def cutoff (i : ℕ) : ℝ := (((i : ℝ)+1) * V L - V C) / ((i : ℝ)-1)

def savingRect (F : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in 0..V L, ∫ y in 0..max r 0, F x y

theorem paper_constants : V C = 54 ∧ V L = 10.83 ∧ V b = 0.801880 * 27 := by
  norm_num [V, C, L, b, U]

theorem saving_terms (F : ℝ → ℝ → ℝ) :
    (∑ i ∈ Finset.Icc (2 : ℕ) 4, ((i:ℝ)-1) * savingRect F (cutoff i)) =
      3 * (∫ x in 0..V L, ∫ y in 0..V z, F x y) := by
  have h2 : max (cutoff 2) 0 = 0 := by norm_num [cutoff, V, L, C, U]
  have h3 : max (cutoff 3) 0 = 0 := by norm_num [cutoff, V, L, C, U]
  have h4 : max (cutoff 4) 0 = V z := by norm_num [cutoff, V, L, C, U, z]
  rw [show Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide]
  norm_num [savingRect, h2, h3, h4]

/-- The (6.6) expression, interpreted as iterated integrals on the actual t-slices. -/
theorem paperMean_formula : paperMean =
    (∫ x in 0..V C, ∫ y in 0..V C - x, jointCDF x y) -
    5 * (∫ x in 0..V L, ∫ y in 0..V C - x, jointCDF x y) +
    10 * savingRect jointCDF (V L) -
    (∑ i ∈ Finset.Icc (2 : ℕ) 4, ((i:ℝ)-1) * savingRect jointCDF (cutoff i)) -
    (∑ k ∈ Finset.range 5, ∫ y in (0:ℝ)..V C - V L, deriv (Hk k) y *
      ∫ t in V L..max (V L) (V C - Hk k y), marginalCDF y - jointCDF (2*t - V b) y) := by
  rw [saving_terms, savingRect, max_eq_left (by unfold V; positivity : 0 ≤ V L)]
  rfl

#print axioms paperMean_formula

end Buchi.S6.Strips
