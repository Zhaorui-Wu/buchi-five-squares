import PointedWindow
import PhysicalOmega
import PhysicalConjugate

/-! Read the automorphisms for the marked tower off one chosen physical
Laurent expansion. They agree with the coefficient action on the base. -/
open IntermediateField AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Gal" => (AA ≃ₐ[ℚ] AA)
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D Z Ω I J Γ : Type}
  [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  [Field Z] [Algebra AA Z] [Algebra D Z] [IsScalarTower AA D Z]
  [Field Ω] [Algebra AA Ω] [Algebra Z Ω] [IsScalarTower AA Z Ω]
  {P : Plane} {x z : ℤ} {u v : D} {H : ℕ}
  {r : J → Z} {y : Γ → Ω} {ψ : Ω →+* LaurentSeries AA}
  {s : PowerSeries ℚ} {w : J ⊕ Γ → PowerSeries AA}

theorem PhysicalSeries.conjΩ_base (e : PhysicalSeries x z u v r y ψ s w)
    (h : PointedPlane P x z u v) (hZ : adjoin D (Set.range r) = ⊤)
    (hΩ : adjoin Z (Set.range y) = ⊤) (hs : SeriesStable w)
    {ι : D →ₐ[AA] LaurentSeries AA} (he : PhysicalChart x z u v ι)
    (hι : ∀ a : D, ψ (algebraMap Z Ω (algebraMap D Z a)) = ι a) (σ : Gal) (a : D) :
    e.conjΩ h hZ hΩ hs σ (algebraMap Z Ω (algebraMap D Z a)) =
      algebraMap Z Ω (algebraMap D Z (he.conjD h σ a)) := by
  apply ψ.injective
  rw [e.conjΩ_apply,hι,hι,he.conjD_apply]

variable [submoduleInProof_4 AA Z] [submoduleInProof_4 AA Ω]
    [Fintype I] [Fintype J] [Fintype Γ]

/-- Only the matching of actual power series and marked constants is
required: both the field automorphisms and their shifted action follow. -/
theorem PointedPlane.windowConjugates (h : PointedPlane P x z u v)
    (mit : MordellPlaneCurves.Statement)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ L (Real.log H)) (hH : (H:ℤ) ≤ z)
    (hg : genusImpl AA D = 1)
    (M : J → Mark AA D) (r : J → Z) (hr : ∀ j, r j ^ 2 = algebraMap D Z (M j).first)
    (hZ : adjoin D (Set.range r) = ⊤) (d : I → J)
    (hin : Function.Injective (fun i => (M (d i)).q)) (i : I)
    (y : Γ → Ω) (g₀ : Γ)
    (hη : y g₀ ^ 2 = algebraMap Z Ω (∏ j, (r (d j) - algebraMap AA Z (M (d j)).a)))
    (hΩ : adjoin Z (Set.range y) = ⊤)
    (hlist : ∀ j, ∃ l, (M (d l)).q = (M j).q)
    (hp : ∀ j, (M j).q.valuationIdentity v < 0)
    (hJ : Fintype.card J ≤ 24 * B)
    (hm : ∀ j, PlaneMark P u v (L (Real.log H)) (M j))
    (e : PhysicalSeries x z u v r y ψ s w) (hs : SeriesStable w)
    (hdesc : RadicalDescent w (L (Real.log H)))
    (horbit : ∀ g : Γ, ∃ (σ : Gal) (τ : J → J),
      w (.inr g) = PowerSeries.map σ.toRingEquiv.toRingHom (w (.inr g₀)) ∧
      (∀ j j', (M (τ j)).q = (M (τ j')).q → (M j).q = (M j').q) ∧
      ∀ j, σ (M j).a = (M (τ j)).a ∧
        w (.inl (τ j)) = PowerSeries.map σ.toRingEquiv.toRingHom (w (.inl j))) :
    H < tower 216 := by
  choose γ τ hy ht hw using horbit
  let σ := fun g => e.conjΩ h hZ hΩ hs (γ g)
  have hy' : (fun g => σ g (y g₀)) = y :=
    funext fun g => e.conjΩ_right h hZ hΩ hs (γ g) g₀ g (hy g)
  refine h.windowAt mit htop hd hL hH hg M r hr hZ d hin i hη σ (by rw [hy']; exact hΩ)
    hlist ?_ hp hJ hm (ψ := ψ) (s := s) (w := w) (by rw [hy']; exact e) hdesc
  intro g
  exact ⟨τ g,ht g,fun j => e.conjΩ_shift h hZ hΩ hs (γ g) _ _ _ _ (hw g j).1 (hw g j).2⟩

#print axioms PhysicalSeries.conjΩ_base
#print axioms PointedPlane.windowConjugates
end
end Buchi.S4
