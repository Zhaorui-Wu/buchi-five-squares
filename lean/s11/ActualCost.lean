import MomentCost
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial
open scoped Pointwise
namespace Buchi.S11
noncomputable section

variable {ι : Type} (p : ℕ) (K : Type) [Field K] (n : ℕ) (w : ι → ℝ)

/-- The cost on the actual AAC polynomial ring. Including the zero
exponent gives cost zero to the zero polynomial. -/
def actualCost (f : idealMvPowerSeries K (fun _ : ι => n)) : ℝ := by
  classical
  exact (insert 0 f.support).sup' (Finset.insert_nonempty _ _) (asIdealEqP p w)

variable {p K n w} {f : idealMvPowerSeries K (fun _ : ι => n)} {L : ℝ}

theorem actualCost_le_iff :
    actualCost p K n w f ≤ L ↔ 0 ≤ L ∧ ∀ a ∈ f.support, asIdealEqP p w a ≤ L := by
  classical
  rw [actualCost, Finset.sup'_le_iff, Finset.forall_mem_insert]
  simp only [asIdealEqP, map_zero]

theorem actualCost_nonneg (p : ℕ) (w : ι → ℝ) (f : idealMvPowerSeries K (fun _ : ι => n)) :
    0 ≤ actualCost p K n w f :=
  (actualCost_le_iff.mp le_rfl).1

theorem actualCost_mem (h : actualCost p K n w f ≤ L) :
    f ∈ submoduleDep p (fun _ : ι => n) K w L := by
  rw [submoduleDep, mem_restrictSupport_iff]
  exact fun a ha => (actualCost_le_iff.mp h).2 a ha

theorem actualCost_bound (p : ℕ) (K : Type) [Field K] (n : ℕ) (w : ι → ℝ) :
    CostBound K (actualCost p K n w) := by
  classical
  have hs (f : idealMvPowerSeries K (fun _ : ι => n)) :
      ∀ a ∈ f.support, asIdealEqP p w a ≤ actualCost p K n w f :=
    (actualCost_le_iff.mp le_rfl).2
  have hc (c : K) : actualCost p K n w (C c) ≤ 0 := by
    refine actualCost_le_iff.mpr ⟨le_rfl, ?_⟩
    intro a ha
    rw [support_C] at ha
    split at ha
    · simp at ha
    · rw [Finset.mem_singleton] at ha
      simp [ha, asIdealEqP]
  refine ⟨?_, ?_, by simpa using hc 0, by simpa using hc 1, hc⟩
  · intro f g
    refine actualCost_le_iff.mpr ⟨le_max_of_le_left (actualCost_nonneg p w f), ?_⟩
    intro a ha
    exact (Finset.mem_union.mp (support_add ha)).elim
      (fun h => le_max_of_le_left (hs f a h)) (fun h => le_max_of_le_right (hs g a h))
  · intro f g
    refine actualCost_le_iff.mpr
      ⟨add_nonneg (actualCost_nonneg p w f) (actualCost_nonneg p w g), ?_⟩
    intro a ha
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul f g ha)
    rw [asIdealEqP, map_add]
    exact add_le_add (hs f i hi) (hs g j hj)

/-- Rescale both the labels and the cutoff by the same positive factor. -/
theorem actualCost_mem_div (d : ℝ) (hd : 0 < d) (h : actualCost p K n w f ≤ L) :
    f ∈ submoduleDep p (fun _ : ι => n) K (fun i => w i / d) (L / d) := by
  rw [submoduleDep, mem_restrictSupport_iff]
  intro a ha
  change asIdealEqP p (fun i => w i / d) a ≤ L / d
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    ((actualCost_le_iff.mp h).2 a ha) hd.le)
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem actualWeight_le {M : ℝ} (hw : ∀ i, w i ≤ M)
    (p : ℕ) (a : ProjectiveVarietiesCondition (fun _ : ι => n)) :
    asIdealEqP p w a ≤ M * asIdealEqP p 1 a := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    Pi.one_apply, one_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right (hw _)
  unfold natDegreeBound
  positivity

theorem actualCost_le {M : ℝ} (hM : 0 ≤ M) (hw : ∀ i, w i ≤ M) (e : ℕ)
    (hf : f ∈ submoduleDep p (fun _ : ι => n) K 1 (e:ℝ)) :
    actualCost p K n w f ≤ M*e := by
  rw [submoduleDep, mem_restrictSupport_iff] at hf
  exact actualCost_le_iff.mpr ⟨mul_nonneg hM (Nat.cast_nonneg _),
    fun a ha => (actualWeight_le hw p a).trans (mul_le_mul_of_nonneg_left (hf ha) hM)⟩

/-- The AAC unit weight is the raw integral weight divided by p^n at depth n+1. -/
theorem actualWeight_unit (p : ℕ) (hp : 0 < p)
    (a : ProjectiveVarietiesCondition (fun _ : ι => n+1)) :
    asIdealEqP p 1 a * (p:ℝ)^n = (Finsupp.weight (fun v => p^v.1.2) a : ℕ) := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum,
    nsmul_eq_mul, Pi.one_apply, one_mul, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, pow_succ]
  field_simp
  norm_cast

theorem actualCost_le_weight {M : ℝ} (hM : 0 ≤ M) (hw : ∀ i, w i ≤ M) (hp : 0 < p)
    (e : ℕ) {f : idealMvPowerSeries K (fun _ : ι => n+1)}
    (hf : ∀ a ∈ f.support, Finsupp.weight (fun v => p^v.1.2) a ≤ e*p^n) :
    actualCost p K (n+1) w f ≤ M*e := by
  apply actualCost_le hM hw e
  rw [submoduleDep, mem_restrictSupport_iff]
  intro a ha
  change asIdealEqP p 1 a ≤ (e:ℝ)
  have hp' : 0 < (p:ℝ)^n := pow_pos (by exact_mod_cast hp) _
  rw [← mul_le_mul_iff_left₀ hp', actualWeight_unit p hp]
  exact_mod_cast hf a ha

/-- A powered base label has its original, unnormalized cost. -/
theorem actualCost_base (p : ℕ) (K : Type) [Field K] (n : ℕ) (w : ι → ℝ)
    (hp : 0 < p) (i : ι) (hi : 0 ≤ w i) :
    actualCost p K (n+1) w (X ⟨(i,0), Nat.zero_lt_succ n⟩ ^ (p^n)) = w i := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  let v : elimInr (fun _ : ι => n+1) := ⟨(i,0), Nat.zero_lt_succ n⟩
  have he : asIdealEqP p w (Finsupp.single v (p^n)) = w i := by
    rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Nat.cast_pow]
    change (p:ℝ)^n * (w i * ((p:ℝ)^(0+1)/(p:ℝ)^(n+1))) = w i
    rw [pow_one, pow_succ]
    field_simp
  change actualCost p K (n+1) w (X v ^ (p^n)) = w i
  apply le_antisymm
  · rw [actualCost_le_iff, support_X_pow]
    exact ⟨hi, fun a ha => (Finset.mem_singleton.mp ha).symm ▸ he.le⟩
  · rw [← he]
    exact (actualCost_le_iff.mp le_rfl).2 _ (by rw [support_X_pow]; exact Finset.mem_singleton_self _)

#print axioms actualCost_bound
#print axioms actualCost_mem_div
#print axioms actualCost_le
#print axioms actualCost_le_weight
#print axioms actualCost_base
end
end Buchi.S11
