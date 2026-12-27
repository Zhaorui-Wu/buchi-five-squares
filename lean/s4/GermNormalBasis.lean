import GermSmallBasis
import GermOrbit
import RadicalDescent

/-! A small basis in the field of specialization suffices: no basis or
height input for the normal closure, and no choice of lifted embeddings. -/

open Module IntermediateField Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {T I J : Type}

theorem RadicalDescent.of_copies (w : T → PowerSeries AA) (l : ℝ)
    (K : Type) [Field K] [Algebra ℚ K] (b : Basis I ℚ K)
    [Fintype J] (σ : J → K →ₐ[ℚ] AA)
    (hσ : ∀ (τ : AA ≃ₐ[ℚ] AA) i, ∃ j, ∀ x, τ (σ i x) = σ j x)
    (hl : 0 ≤ l) (hd : Fintype.card J ≤ 24*B)
    (hb : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (b i)‖ ≤ Real.exp ((B:ℝ)^82*l))
    (hi : ∀ i, IsIntegral ℤ (b i))
    (hc : ∀ j n, PowerSeries.coeff n (w j) ∈ germOrbitField (fun j x => σ j x))
    (hs : SeriesStable w) : RadicalDescent w l := by
  let E := germOrbitField (fun j x => σ j x)
  obtain ⟨hfin,hE⟩ := germOrbit_degree (fun j x => σ j x) hσ
  let _ : FiniteDimensional ℚ E := hfin
  obtain ⟨τ,hgen⟩ := germOrbit_restrict σ
  obtain ⟨A,_,c,hc',hint⟩ := small_basis_of_copies b τ hgen hb hi
  refine RadicalDescent.of_coefficients w l E c E.val (hE.trans (Nat.factorial_le hd))
    ?_ hint (fun j n => ⟨⟨_,hc j n⟩,rfl⟩) hs
  intro ψ a
  apply (hc' ψ a).trans
  apply Real.exp_le_exp.mpr
  have h : (Fintype.card J:ℝ) ≤ 24*B := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (B:ℝ)^82*l)).trans_eq (by ring)

theorem germOrbit_normal (K : Type) [Field K] [Algebra ℚ K] :
    germOrbitField (fun (σ : K →ₐ[ℚ] AA) x => σ x) = normalClosure ℚ K AA := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    obtain ⟨σ,x,rfl⟩ := Set.mem_iUnion.mp ha
    exact σ.fieldRange_le_normalClosure ⟨x,rfl⟩
  · rw [normalClosure_def]
    refine iSup_le fun σ => ?_
    rintro _ ⟨x,rfl⟩
    exact germOrbit_mem (fun (σ : K →ₐ[ℚ] AA) x => σ x) σ x

theorem RadicalDescent.of_normalClosure (w : T → PowerSeries AA) (l : ℝ)
    (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (b : Basis I ℚ K)
    (hl : 0 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (hb : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (b i)‖ ≤ Real.exp ((B:ℝ)^82*l))
    (hi : ∀ i, IsIntegral ℤ (b i))
    (hc : ∀ j n, PowerSeries.coeff n (w j) ∈ normalClosure ℚ K AA)
    (hs : SeriesStable w) : RadicalDescent w l := by
  refine RadicalDescent.of_copies w l K b (fun σ : K →ₐ[ℚ] AA => σ)
    (fun τ σ => ⟨τ.toAlgHom.comp σ,fun _ => rfl⟩) hl ?_ hb hi ?_ hs
  · rwa [AlgHom.card]
  · rw [germOrbit_normal]
    exact hc

#print axioms RadicalDescent.of_normalClosure
end
end Buchi.S4
