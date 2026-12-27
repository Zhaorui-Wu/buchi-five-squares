import SamplingGlobalWeight
open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]

/-- Global coefficient estimate for the rational equation. No primitive
integral representative or prior coefficient bound is needed. The row
input charges both coordinates of each sample, with a coordinate 1. -/
theorem rationalSampleHeight {x y : F} (hx : Transcendental k x)
    {G : MvPolynomial (Fin 2) ℚ} (hi : Irreducible (map (algebraMap ℚ k) G))
    (hr : aeval ![x,y] (map (algebraMap ℚ k) G) = 0)
    (hgen : k⟮x,y⟯ = ⊤) (hy : y ∈ pImpl (natDegreeBound k x)⁻)
    {n : ℕ} (hn : finrank k⟮x⟯ F = n) {H : ℝ} (hH : 0 ≤ H)
    (hrows : ∀ P : Fin (n^2+1) → valuationSubringInProof k F, Function.Injective P →
      (∀ i, (natDegreeBound k x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:k)) →
      SampleBudget (fun i => (P i).ev y) H) :
    ∃ j : Fin 2 →₀ ℕ, G.coeff j ≠ 0 ∧ ∀ m, Height.logHeight₁ (G.coeff m / G.coeff j) ≤
      Real.log (Nat.factorial (Fintype.card (SampleIndex n)) : ℝ) +
        (Fintype.card (SampleIndex n) : ℝ) * n * H := by
  have hc := samplingCertificate hx hi hr hgen hy
  rw [hn] at hc
  obtain ⟨hdeg,-,P,hinj,hP,-,j,hj,r,hd,hcr⟩ := hc
  have hcoeff (a : SampleIndex n) :
      sampleCoeffs (map (algebraMap ℚ k) G) n a = algebraMap ℚ k (G.coeff a.val) :=
    coeff_map _ _ _
  rw [hcoeff] at hj
  refine ⟨j.val,(map_ne_zero _).mp hj,fun m => ?_⟩
  by_cases hm : (m.sum fun _ e => e) ≤ n
  · let i : SampleIndex n := ⟨m,hm⟩
    apply sampleRatioHeight hH (hrows P hinj hP) j r i hd
    rw [map_div₀, ← hcr i, hcoeff, hcoeff]
  · have h0 : G.coeff m = 0 := by
      by_contra h
      have hmem : m ∈ (map (algebraMap ℚ k) G).support :=
        mem_support_iff.mpr (by rw [coeff_map]; exact (map_ne_zero _).mpr h)
      exact hm ((le_totalDegree hmem).trans hdeg.le)
    rw [h0, zero_div, Height.logHeight₁_zero]
    apply add_nonneg _ (by positivity)
    apply Real.log_nonneg
    exact_mod_cast Nat.factorial_pos _

#print axioms rationalSampleHeight
end Buchi.S4
