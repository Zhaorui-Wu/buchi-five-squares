import PointedMark
import MarkGermRegularSources
import PrimitiveGerm

/-! At a physical point the original two coordinates have rational
germs. Only the radical coordinates require a field of definition. -/
open IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

/-- The residual arithmetic data concern only the radicals. In particular
there is no permutation or descent hypothesis on the scaled ordinate. -/
def RadicalDescent {T : Type} (w : T → PowerSeries AA) (l : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : FiniteDimensional ℚ E)
    (I : Type) (_ : Fintype I) (b : Basis I ℚ E) (e : E →ₐ[ℚ] AA)
    (ρ : T → (E →ₐ[ℚ] AA) → T) (W : T → PowerSeries E),
    finrank ℚ E ≤ Nat.factorial (24*B) ∧
    (∀ ψ : E →+* ℂ, ∀ j, ‖ψ (b j)‖ ≤ Real.exp (24*(B:ℝ)^83*l)) ∧
    (∀ j, IsIntegral ℤ (b j)) ∧ (∀ j, ρ j e = j) ∧
    ∀ j τ, w (ρ j τ) = PowerSeries.map τ.toRingHom (W j)

theorem rational_conjugate {E : Type} [Field E] [Algebra ℚ E]
    (τ : E →ₐ[ℚ] AA) (s : PowerSeries ℚ) :
    rationalGerm s = conjugateGerm τ (PowerSeries.map (algebraMap ℚ E) s) := by
  change HahnSeries.ofPowerSeries ℤ AA (PowerSeries.map (algebraMap ℚ AA) s) =
    HahnSeries.ofPowerSeries ℤ AA _
  congr 1
  ext n
  simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,τ.commutes]

variable {D Z Ω I J Γ : Type}
  [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  [Field Z] [Algebra AA Z] [Algebra D Z] [IsScalarTower AA D Z]
  [Field Ω] [Algebra AA Ω] [Algebra Z Ω] [IsScalarTower AA Z Ω]
  [Fintype I] {P : Plane} {x z : ℤ} {u v : D}

/-- The rational germs and the regular expansions of the two radical
layers are all taken in the same Laurent series field. -/
def PhysicalSeries (x z : ℤ) (u v : D) (r : J → Z) (y : Γ → Ω)
    (ψ : Ω →+* LaurentSeries AA) (s : PowerSeries ℚ) (w : J ⊕ Γ → PowerSeries AA) : Prop :=
  (∀ c : AA, ψ (algebraMap AA Ω c) = HahnSeries.C c) ∧
  ψ (algebraMap Z Ω (algebraMap D Z v)) =
    rationalGerm (PowerSeries.C (z:ℚ)+PowerSeries.X) ∧
  ψ (algebraMap Z Ω (algebraMap D Z u)) = rationalGerm s ∧ s.constantCoeff = x ∧
  ∀ j, ψ (planeSources u r y (some j)) = HahnSeries.ofPowerSeries ℤ AA (w j)

theorem PointedPlane.radicalGerms (h : PointedPlane P x z u v)
    (M : J → Mark AA D) (r : J → Z) (hr : ∀ j, r j ^ 2 = algebraMap D Z (M j).first)
    (hZ : adjoin D (Set.range r) = ⊤) (d : I → J)
    {η : Ω} (hη : η ^ 2 = algebraMap Z Ω (∏ j, (r (d j) - algebraMap AA Z (M (d j)).a)))
    (σ : Γ → Ω ≃+* Ω) (hX : adjoin Z (Set.range fun g => σ g η) = ⊤)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (M (τ j)).q = (M (τ j')).q → (M j).q = (M j').q) ∧
      ∀ j, σ g (algebraMap Z Ω (r j - algebraMap AA Z (M j).a)) =
        algebraMap Z Ω (r (τ j) - algebraMap AA Z (M (τ j)).a))
    (hp : ∀ j, (M j).q.valuationIdentity v < 0) :
    ∃ ψ s w, PhysicalSeries x z u v r (fun g => σ g η) ψ s w := by
  obtain ⟨ι,s,hι,hu,hx,hv⟩ := h.expansion
  obtain ⟨ψ,w,hψ,hv',he,_,hw⟩ := marked_source_germs M r hr hZ d hη σ hX hσ ι hι hv hu hp
  exact ⟨ψ,s,fun j => w (some j),hψ,hv',(he u).trans hu,hx,fun j => hw (some j)⟩

#print axioms PointedPlane.radicalGerms
#print axioms rational_conjugate
end
end Buchi.S4
