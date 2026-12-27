import GermPowerBasis

/-! Small bases directly from the discriminant bound at specialization.
Minkowski applied to a box thin at every infinite place but one produces
an integral primitive element, avoiding any successive-minima input. -/

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open IntermediateField Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
open scoped NNReal ENNReal
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
variable (K : Type) [Field K] [NumberField K]

theorem germ_small_primitive :
    ∃ a : K, IntermediateField.adjoin ℚ {a} = ⊤ ∧ IsIntegral ℤ a ∧
      ∀ ψ : K →+* ℂ, ‖ψ a‖ ≤ (2:ℝ)^(Module.finrank ℚ K) * Real.sqrt |(discr K:ℝ)| + 2 := by
  classical
  let X : ℝ≥0 := 2^(Module.finrank ℚ K) * NNReal.sqrt ‖discr K‖₊
  have hX : minkowskiBound K 1 < (↑(X+1) : ℝ≥0∞) := by
    apply lt_of_le_of_lt _ (ENNReal.coe_lt_coe.mpr (show X < X+1 by simp))
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
      mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
    unfold X
    rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, mul_comm _ ((2:ℝ≥0∞)^_)]
    exact mul_le_mul_right (by simpa only [one_mul] using
      (mul_le_mul_left (pow_le_one₀ (by positivity) (by simp) : (2:ℝ≥0∞)⁻¹ ^
       nrComplexPlaces K ≤ 1) (↑(NNReal.sqrt ‖discr K‖₊) : ℝ≥0∞))) _
  have he : (2:ℝ)^(Module.finrank ℚ K) * Real.sqrt |(discr K:ℝ)| + 2 =
      ((X+1:ℝ≥0):ℝ)+1 := by
    simp only [X, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs, NNReal.coe_one]
    ring
  rw [he]
  let w : InfinitePlace K := Classical.arbitrary _
  by_cases hw : IsReal w
  · have h : minkowskiBound K 1 < convexBodyLTFactor K * (X+1) := by
      refine hX.trans_le ?_
      exact le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K)
    obtain ⟨a,ha,hb⟩ := exists_primitive_element_lt_of_isReal K hw h
    refine ⟨a,ha,a.isIntegral_coe,(InfinitePlace.le_iff_le _ _).mp (fun v => (hb v).le.trans ?_)⟩
    exact max_le (by simp) (by simp; positivity)
  · have h : minkowskiBound K 1 < convexBodyLT'Factor K * (X+1) := by
      refine hX.trans_le ?_
      exact le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K)
    obtain ⟨a,ha,hb⟩ := exists_primitive_element_lt_of_isComplex K
      (not_isReal_iff_isComplex.mp hw) h
    refine ⟨a,ha,a.isIntegral_coe,(InfinitePlace.le_iff_le _ _).mp (fun v => (hb v).le.trans ?_)⟩
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [NNReal.coe_nonneg (X+1)]⟩

private theorem disc_budget {d : ℕ} {l D : ℝ} (hl : 1 ≤ l) (hd : d ≤ 24*B)
    (hp : 0 < D) (hD : Real.log D ≤ (B:ℝ)^76*l) :
    2^d * Real.sqrt D + 2 ≤ Real.exp ((B:ℝ)^80*l) := by
  have h₀ := zero_le_one.trans hl
  have hd' : (2:ℝ) + d ≤ (B:ℝ)^2 := by
    exact_mod_cast (Nat.add_le_add_left hd 2).trans (by decide : 2 + 24*B ≤ B^2)
  have hs : Real.sqrt D ≤ Real.exp ((B:ℝ)^76*l) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, ((Real.log_le_iff_le_exp hp).mp hD).trans
      (le_self_pow₀ (Real.one_le_exp_iff.mpr (by positivity)) (by decide))⟩
  have hd₂ : (2:ℝ)^d ≤ Real.exp d := by
    rw [← mul_one (d:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
  let Y := Real.exp (d+(B:ℝ)^76*l)
  have hY : 1 ≤ Y := Real.one_le_exp_iff.mpr (by positivity)
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (by decide : 1 ≤ B)
  calc
    _ ≤ Y + 2 := by unfold Y; rw [Real.exp_add]; gcongr
    _ ≤ 3 * Y := by linarith
    _ ≤ Real.exp 2 * Y := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (2:ℝ)]) (zero_le_one.trans hY)
    _ ≤ _ := by
      unfold Y
      rw [← Real.exp_add, Real.exp_le_exp, ← add_assoc]
      have hd₃ := hd'.trans ((pow_le_pow_right₀ hB (by decide : 2 ≤ 76)).trans
        (le_mul_of_one_le_right (by positivity) hl))
      refine (add_le_add_left hd₃ _).trans ?_
      rw [← two_mul, ← mul_assoc, show 80 = 4 + 76 by rfl, pow_add]
      gcongr
      exact_mod_cast (by decide : 2 ≤ B^4)

theorem RadicalDescent.of_discriminant {T : Type} (w : T → PowerSeries AA) (l : ℝ)
    (hl : 1 ≤ l) (hd : Module.finrank ℚ K ≤ 24*B)
    (hD : Real.log |(discr K:ℝ)| ≤ (B:ℝ)^76*l)
    (hc : ∀ j n, PowerSeries.coeff n (w j) ∈ normalClosure ℚ K AA)
    (hw : SeriesStable w) : RadicalDescent w l := by
  obtain ⟨a,ha,hi,hb⟩ := germ_small_primitive K
  refine of_generators w l ha (zero_le_one.trans hl) hd ?_ ?_ hc hw
  · rintro ψ x (rfl : x = a)
    exact (hb ψ).trans (disc_budget hl hd
      (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)) hD)
  · rintro x (rfl : x = a)
    exact hi

theorem RadicalDescent.of_discriminant_jets {T : Type} (w : T → PowerSeries AA) (l : ℝ)
    (hl : 1 ≤ l) (hd : Module.finrank ℚ K ≤ 24*B)
    (hD : Real.log |(discr K:ℝ)| ≤ (B:ℝ)^76*l)
    {N : ℕ} (hsep : JetsSeparate w N)
    (hc : ∀ j n, n < N → PowerSeries.coeff n (w j) ∈ normalClosure ℚ K AA)
    (hw : SeriesStable w) : RadicalDescent w l :=
  of_discriminant K w l hl hd hD
    (fun j => hw.coeff_mem_of_jet _ j N (fun i => hsep i j) (hc j)) hw

#print axioms RadicalDescent.of_discriminant_jets
end
end Buchi.S4
