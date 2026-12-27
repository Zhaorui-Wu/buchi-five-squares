import MordellReturnFamily
import SamplingGlobal

open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement

namespace Buchi.S4.Window
noncomputable section

/-- The determinant contributes one log-factorial, not a factorial
multiple of the logarithmic height. -/
theorem logFactorial (m : ℕ) : Real.log (Nat.factorial m) ≤ (m : ℝ) ^ 2 := by
  have hf : 0 < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hl : Real.log (m : ℝ) ≤ m := by
    by_cases h : m = 0
    · simp [h]
    · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc
    _ ≤ Real.log ((m : ℝ)^m) := Real.log_le_log hf (by exact_mod_cast m.factorial_le_pow)
    _ ≤ _ := by rw [Real.log_pow, pow_two]; exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- The complete numerical charge of a minor of the sampling matrix. -/
theorem minorBudget {m n : ℕ} {l : ℝ} (hl : 1 ≤ l)
    (hn : n ≤ 32 * B) (hm : m ≤ (n + 1)^2) :
    Real.log (Nat.factorial m) + (m : ℝ) * n * ((B : ℝ) ^ 88 * l) ≤
      (B : ℝ) ^ 93 * l := by
  have hb : (2:ℝ) ≤ B := by norm_num [B, M]
  have hb1 : (1:ℝ) ≤ B := one_le_two.trans hb
  have h₀ : m ≤ (32 * B + 1)^2 := hm.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)
  have hm' : (m:ℝ)^2 ≤ (B:ℝ)^6 := by
    exact_mod_cast (Nat.pow_le_pow_left h₀ 2).trans
      (by decide : ((32 * B + 1)^2)^2 ≤ B^6)
  have hmn : (m:ℝ)*n ≤ (B:ℝ)^4 := by
    exact_mod_cast (Nat.mul_le_mul h₀ hn).trans
      (by decide : (32 * B + 1)^2 * (32 * B) ≤ B^4)
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  calc
    _ ≤ (B:ℝ)^92 * l + (B:ℝ)^4 * ((B:ℝ)^88 * l) :=
      add_le_add (((logFactorial m).trans hm').trans
        ((pow_le_pow_right₀ hb1 (by decide : 6 ≤ 92)).trans
          (le_mul_of_one_le_right (by positivity) hl)))
        (mul_le_mul_of_nonneg_right hmn (by positivity))
    _ = 2 * ((B:ℝ)^92 * l) := by ring
    _ ≤ (B:ℝ) * ((B:ℝ)^92 * l) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

private theorem map_rat_pair {R S : Type} [CommRing R] [CommRing S]
    (j : R →+* S) (f : ℚ →+* R) (g : ℚ →+* S)
    (G : MvPolynomial (Fin 2) ℚ) (a b : R) :
    j (G.eval₂ f ![a,b]) = G.eval₂ g ![j a,j b] := by
  rw [eval₂_comp_left, Subsingleton.elim (j.comp f) g]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem specializeRat {A S R : Type} [CommRing A] [CommRing S] [CommRing R]
    {G : MvPolynomial (Fin 2) ℚ} {x y : A} {f : ℚ →+* A}
    (hr : G.eval₂ f ![x,y] = 0)
    (ι : A →+* S) (j : R →+* S) (hj : Function.Injective j) (res : R →+* ℚ)
    (h : ℚ →+* R) (g : ℚ →+* S)
    {s t : R} (hs : ι x = j s) (ht : ι y = j t) :
    eval ![res s, res t] G = 0 := by
  have he : G.eval₂ h ![s,t] = 0 := by
    apply hj
    rw [map_rat_pair j h g, ← hs, ← ht, ← map_rat_pair ι f g, hr, map_zero, map_zero]
  change G.eval₂ (RingHom.id ℚ) ![res s, res t] = 0
  rw [← map_rat_pair res h, he, map_zero]

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

theorem markedRat {G : MvPolynomial (Fin 2) ℚ} {x y : Ω}
    (hr : aeval ![x,y] (map (algebraMap ℚ AlgebraicNumbers) G) = 0)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t) :
    eval ![s.constantCoeff, t.constantCoeff] G = 0 := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map] at hr
  exact specializeRat hr ι rationalGerm germ_injective PowerSeries.constantCoeff
    PowerSeries.C (rationalGerm.comp PowerSeries.C) hs ht

/-- Divide the equation by any single nonzero coefficient. The new equation
has the same geometric certificate and physical point; its affine coefficient
heights are exactly the rational projective ratios supplied by Cramer's rule. -/
theorem ratioMordell (mit : MordellPlaneCurves.Statement)
    {G : MvPolynomial (Fin 2) ℚ} {j : Fin 2 →₀ ℕ} {H ξ : ℕ} {w : ℚ}
    (hdeg : G.totalDegree ≤ 32 * B)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) G))
    (hp : eval ![(ξ:ℚ), w] G = 0) (hξ : H ≤ ξ)
    (hj : G.coeff j ≠ 0)
    (hc : ∀ i, Height.logHeight₁ (G.coeff i / G.coeff j) ≤ (B:ℝ)^93 * L (Real.log H)) :
    H < tower 216 := by
  by_contra! hbig
  let u := MvPolynomial.C (σ := Fin 2) (G.coeff j)⁻¹
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr (inv_ne_zero hj)).map MvPolynomial.C
  have hd : (u * G).totalDegree ≤ 32 * B := (totalDegree_mul u G).trans (by
    simpa [u] using hdeg)
  have hi : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (u * G)) := by
    rw [mul_comm, map_mul]
    obtain ⟨hirr, F, hf, hA, x, y, g, hx, hgen, hr, hg, hgenus⟩ := hG
    refine ⟨(irreducible_mul_isUnit (hu.map _)).mpr hirr, F, hf, hA, x, y, g,
      hx, hgen, ?_, hg, hgenus⟩
    rw [map_mul, hr, zero_mul]
  have hheight (i) : absoluteLogHeight ((u * G).coeff i) ≤ (B:ℝ)^93 * L (Real.log H) := by
    rw [show u = MvPolynomial.C (G.coeff j)⁻¹ from rfl, coeff_C_mul, mul_comm,
      ← div_eq_mul_inv]
    simpa [absoluteLogHeight] using hc i
  have he : eval ![(ξ:ℚ),w] (u * G) = 0 := by rw [map_mul, hp, mul_zero]
  have hm := rationalMordell mit hd hi hheight he
  have hl := log_window hbig
  have hH := (tower_pos 216).trans_le hbig
  have : NeZero ξ := ⟨(hH.trans_le hξ).ne'⟩
  have hax : absoluteLogHeight (ξ:ℚ) = Real.log ξ := by
    simp [absoluteLogHeight, Rat.logHeight₁_natCast]
  have ha : 15 * (↑(32 * B) : ℝ) ≤ 24000 * B := by norm_num [B, M]
  have hd' := to_majorant ((dy_pos _).le.trans hl) (by positivity) ha (by decide : 93 ≤ 250)
  apply (absorb hl).not_ge
  apply le_trans _ ((le_max_left _ _).trans (hm.trans hd'))
  rw [hax]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hξ)

variable [submoduleInProof_4 AlgebraicNumbers Ω]

/-- A rational plane image and its projective coefficient ratios suffice;
no primitive integral model is needed. -/
theorem ratioGerm (mit : MordellPlaneCurves.Statement)
    {H ξ : ℕ} {G : MvPolynomial (Fin 2) ℚ} {x y : Ω}
    (hg : 2 ≤ genusImpl AlgebraicNumbers Ω)
    (hx : Transcendental AlgebraicNumbers x)
    (hpole : y ∈ pImpl (natDegreeBound AlgebraicNumbers x)⁻)
    (hn : finrank AlgebraicNumbers⟮x⟯ Ω ≤ 32 * B)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (hi : Irreducible (map (algebraMap ℚ AlgebraicNumbers) G))
    (hr : aeval ![x,y] (map (algebraMap ℚ AlgebraicNumbers) G) = 0)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    {j : Fin 2 →₀ ℕ} (hj : G.coeff j ≠ 0)
    (hc : ∀ i, Height.logHeight₁ (G.coeff i / G.coeff j) ≤ (B:ℝ)^93 * L (Real.log H))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  have hpoint := markedRat hr ι hs ht
  rw [hξ] at hpoint
  have hdeg : G.totalDegree = finrank AlgebraicNumbers⟮x⟯ Ω := by
    rw [← planeDegreeEq hx hi hr hgen hpole]
    unfold totalDegree
    rw [support_map_of_injective _ (algebraMap ℚ AlgebraicNumbers).injective]
  exact ratioMordell mit (hdeg.le.trans hn)
    ⟨hi, Ω, inferInstance, inferInstance, x, y, _, hx, hgen, hr, hg, publicGenus⟩
    hpoint hH hj hc

#print axioms ratioGerm
/-- Entry point from the bounds on sample rows. The number and heights
of coefficients are derived, not assumed. -/
theorem sampledGerm (mit : MordellPlaneCurves.Statement)
    {H ξ : ℕ} {G : MvPolynomial (Fin 2) ℚ} {x y : Ω}
    (hg : 2 ≤ genusImpl AlgebraicNumbers Ω)
    (hx : Transcendental AlgebraicNumbers x)
    (hpole : y ∈ pImpl (natDegreeBound AlgebraicNumbers x)⁻)
    (hn : finrank AlgebraicNumbers⟮x⟯ Ω ≤ 32 * B)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (hi : Irreducible (map (algebraMap ℚ AlgebraicNumbers) G))
    (hr : aeval ![x,y] (map (algebraMap ℚ AlgebraicNumbers) G) = 0)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    (hrows : let n := finrank AlgebraicNumbers⟮x⟯ Ω
      ∀ P : Fin (n^2+1) → valuationSubringInProof AlgebraicNumbers Ω, Function.Injective P →
      (∀ i, (natDegreeBound AlgebraicNumbers x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:AlgebraicNumbers)) →
      SampleBudget (fun i => (P i).ev y) ((B:ℝ)^88 * L (Real.log H)))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  have hl := lambda_one (Real.log_natCast_nonneg H)
  have hl0 := zero_le_one.trans hl
  obtain ⟨j,hj,hc⟩ := rationalSampleHeight hx hi hr hgen hpole rfl (by positivity) hrows
  exact ratioGerm mit hg hx hpole hn hgen hi hr ι hs ht hj
    (fun i => (hc i).trans (minorBudget hl hn (sampleColumns _))) hξ hH

#print axioms sampledGerm
end
end Buchi.S4.Window
