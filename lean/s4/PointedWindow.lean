import PointedSeries
import SpecializeWindow

/-! Apply the quantitative window theorem at a pointed plane model.
The original coordinates, their power basis, the two regular radical
layers and all marked norm certificates are derived here. -/
open IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D Z Ω I J Γ : Type}
  [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  [Field Z] [Algebra AA Z] [submoduleInProof_4 AA Z]
  [Algebra D Z] [IsScalarTower AA D Z]
  [Field Ω] [Algebra AA Ω] [submoduleInProof_4 AA Ω]
  [Algebra Z Ω] [IsScalarTower AA Z Ω]
  [Fintype I] [Fintype J] [Fintype Γ]
  {P : Plane} {x z : ℤ} {u v : D} {H : ℕ}

theorem PointedPlane.windowAt (h : PointedPlane P x z u v)
    (mit : MordellPlaneCurves.Statement)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ L (Real.log H)) (hH : (H:ℤ) ≤ z)
    (hg : genusImpl AA D = 1)
    (M : J → Mark AA D) (r : J → Z) (hr : ∀ j, r j ^ 2 = algebraMap D Z (M j).first)
    (hZ : adjoin D (Set.range r) = ⊤) (d : I → J)
    (hin : Function.Injective (fun i => (M (d i)).q)) (i : I)
    {η : Ω} (hη : η ^ 2 = algebraMap Z Ω (∏ j, (r (d j) - algebraMap AA Z (M (d j)).a)))
    (σ : Γ → Ω ≃+* Ω) (hX : adjoin Z (Set.range fun g => σ g η) = ⊤)
    (hlist : ∀ j, ∃ l, (M (d l)).q = (M j).q)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (M (τ j)).q = (M (τ j')).q → (M j).q = (M j').q) ∧
      ∀ j, σ g (algebraMap Z Ω (r j - algebraMap AA Z (M j).a)) =
        algebraMap Z Ω (r (τ j) - algebraMap AA Z (M (τ j)).a))
    (hp : ∀ j, (M j).q.valuationIdentity v < 0)
    (hJ : Fintype.card J ≤ 24 * B)
    (hm : ∀ j, PlaneMark P u v (L (Real.log H)) (M j))
    {ψ : Ω →+* LaurentSeries AA} {s : PowerSeries ℚ} {w : J ⊕ Γ → PowerSeries AA}
    (hgerms : PhysicalSeries x z u v r (fun g => σ g η) ψ s w)
    (hdesc : RadicalDescent w (L (Real.log H))) :
    H < tower 216 := by
  obtain ⟨E,_,_,_,I',_,b,e,ρ,W,hE,hb,hint,hρ,hW⟩ := hdesc
  obtain ⟨hψ,hv,hu,_,hw⟩ := hgerms
  obtain ⟨hA,hn,_,_⟩ := h.power htop
  obtain ⟨_,hA',hc⟩ := planeHeight P hL
  let ρ' : Option (J ⊕ Γ) → (E →ₐ[ℚ] AA) → Option (J ⊕ Γ) :=
    fun j τ => j.map (fun k => ρ k τ)
  let W' : Option (J ⊕ Γ) → PowerSeries E
    | none => PowerSeries.map (algebraMap ℚ E) ((planeA P : PowerSeries ℚ)*s)
    | some j => W j
  have hρ' (j) : ρ' j e = j := by cases j <;> simp [ρ',hρ]
  have hw' (j τ) : ψ (planeSources ((planeA P:D)*u) r (fun g => σ g η) (ρ' j τ)) =
      conjugateGerm τ (W' j) := by
    cases j with
    | none =>
      change ψ (algebraMap Z Ω (algebraMap D Z ((planeA P:D)*u))) =
        conjugateGerm τ (PowerSeries.map (algebraMap ℚ E) _)
      rw [← rational_conjugate,map_mul,map_mul,map_mul,hu,map_mul]
      simp only [map_intCast]
    | some j =>
      have hsrc : planeSources ((planeA P:D)*u) r (fun g => σ g η) (ρ' (some j) τ) =
          planeSources u r (fun g => σ g η) (some (ρ j τ)) := by
        change planeSources _ _ _ (some (ρ j τ)) = _
        cases ρ j τ <;> rfl
      rw [hsrc,hw,hW]
      rfl
  have hξ : (PowerSeries.C (z:ℚ)+PowerSeries.X).constantCoeff = (z.toNat:ℚ) := by
    simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    exact_mod_cast (show z = (z.toNat:ℤ) by omega)
  exact windowFromPlane mit M r hg hr hZ d hin i hη σ hX hlist hσ rfl
    h.gen_v hA ψ hψ hv b e hE (htop.trans_le hd) hn (planeQ P)
    (planeQ_degree P htop) (planeEquation P u v htop h.generic) hA' hc hp
    ρ' hρ' W' hw' hJ hb hint (fun j => h.markedNorm htop hd hL (hp j) (hm j))
    hξ (by omega)

theorem PointedPlane.window (h : PointedPlane P x z u v)
    (mit : MordellPlaneCurves.Statement)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ L (Real.log H)) (hH : (H:ℤ) ≤ z)
    (hg : genusImpl AA D = 1)
    (M : J → Mark AA D) (r : J → Z) (hr : ∀ j, r j ^ 2 = algebraMap D Z (M j).first)
    (hZ : adjoin D (Set.range r) = ⊤) (d : I → J)
    (hin : Function.Injective (fun i => (M (d i)).q)) (i : I)
    {η : Ω} (hη : η ^ 2 = algebraMap Z Ω (∏ j, (r (d j) - algebraMap AA Z (M (d j)).a)))
    (σ : Γ → Ω ≃+* Ω) (hX : adjoin Z (Set.range fun g => σ g η) = ⊤)
    (hlist : ∀ j, ∃ l, (M (d l)).q = (M j).q)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (M (τ j)).q = (M (τ j')).q → (M j).q = (M j').q) ∧
      ∀ j, σ g (algebraMap Z Ω (r j - algebraMap AA Z (M j).a)) =
        algebraMap Z Ω (r (τ j) - algebraMap AA Z (M (τ j)).a))
    (hp : ∀ j, (M j).q.valuationIdentity v < 0)
    (hJ : Fintype.card J ≤ 24 * B)
    (hm : ∀ j, PlaneMark P u v (L (Real.log H)) (M j))
    (hdesc : ∀ ψ s w, PhysicalSeries x z u v r (fun g => σ g η) ψ s w →
       RadicalDescent w (L (Real.log H))) :
    H < tower 216 := by
  obtain ⟨ψ,s,w,hgerms⟩ := h.radicalGerms M r hr hZ d hη σ hX hσ hp
  exact h.windowAt mit htop hd hL hH hg M r hr hZ d hin i hη σ hX hlist hσ hp hJ hm
    hgerms (hdesc ψ s w hgerms)

#print axioms PointedPlane.windowAt
#print axioms PointedPlane.window
end
end Buchi.S4
