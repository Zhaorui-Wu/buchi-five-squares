import WindowInsideField
import PointedConjugates

/-! Build both function fields inside the given Laurent series field.
The prescribed germs, including their signs, are retained throughout. -/
open IntermediateField AlgebraicFunctionFields.V Buchi.S3
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "LS" => LaurentSeries AA
local notation "Gal" => (AA ≃ₐ[ℚ] AA)

variable {D I J Γ : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  [Fintype I] [Fintype J] [Fintype Γ]
  {P : MvPolynomial (Fin 2) ℤ} {x z : ℤ} {u v : D} {H : ℕ} {e : D →ₐ[AA] LS}

omit [submoduleInProof_4 AA D] [Fintype J] in
private theorem inside_shift {Z : Type} [Field Z] [Algebra AA Z] (ι : Z →ₐ[AA] LS)
    (r : J → Z) (t : J → PowerSeries AA) (ht : ∀ j, ι (r j) = (t j : LS))
    (M : J → Mark AA D) (d : I → J) (σ : Gal) (τ : J → J)
    (hτ : ∀ j, σ (M j).a = (M (τ j)).a ∧
      t (τ j) = PowerSeries.map σ.toRingEquiv.toRingHom (t j)) :
    conjugate σ (∏ j, ((t (d j) : LS) - algebraMap AA LS (M (d j)).a)) =
      ι (∏ j, (r (τ (d j)) - algebraMap AA Z (M (τ (d j))).a)) := by
  rw [map_prod,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub,map_sub,conjugate_const,ι.commutes,ht,(hτ (d i)).1,(hτ (d i)).2]
  exact congrArg (fun c : LS => c - _) (conjugate_series σ (t (d i)))

theorem PointedPlane.windowInside (h : PointedPlane P x z u v)
    (mit : MordellPlaneCurves.Statement)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ L (Real.log H)) (hH : (H:ℤ) ≤ z)
    (hg : genusImpl AA D = 1) (he : PhysicalChart x z u v e)
    (M : J → Mark AA D) (t : J → PowerSeries AA)
    (ht : ∀ j, (t j : LS)^2 = e (M j).first)
    (d : I → J) (hin : Function.Injective (fun i => (M (d i)).q)) (i : I)
    (y : Γ → PowerSeries AA) (g₀ : Γ)
    (hy : (y g₀ : LS)^2 = ∏ j, ((t (d j) : LS) - algebraMap AA LS (M (d j)).a))
    (hlist : ∀ j, ∃ l, (M (d l)).q = (M j).q)
    (hp : ∀ j, (M j).q.valuationIdentity v < 0)
    (hJ : Fintype.card J ≤ 24 * B)
    (hm : ∀ j, PlaneMark P u v (L (Real.log H)) (M j))
    (hs : SeriesStable (Sum.elim t y))
    (hdesc : RadicalDescent (Sum.elim t y) (L (Real.log H)))
    (horbit : ∀ g : Γ, ∃ (σ : Gal) (τ : J → J),
      y g = PowerSeries.map σ.toRingEquiv.toRingHom (y g₀) ∧
      (∀ j j', (M (τ j)).q = (M (τ j')).q → (M j).q = (M j').q) ∧
      ∀ j, σ (M j).a = (M (τ j)).a ∧
        t (τ j) = PowerSeries.map σ.toRingEquiv.toRingHom (t j)) :
    H < tower 216 := by
  obtain ⟨Z,_,_,_,_,_,ι,r,hι,hr,hZ⟩ := adjoinSquareField e (fun j => (t j : LS))
    (fun j => ⟨(M j).first,ht j⟩)
  have hr₂ (j : J) : r j ^ 2 = algebraMap D Z (M j).first := by
    apply (show Function.Injective ι from ι.injective)
    rw [map_pow,hr,hι,ht]
  have hall (g : Γ) : ∃ a : Z, (y g : LS)^2 = ι a := by
    obtain ⟨σ,τ,hg',_,hτ⟩ := horbit g
    refine ⟨∏ j, (r (τ (d j)) - algebraMap AA Z (M (τ (d j))).a), ?_⟩
    have hy' : (y g : LS) = conjugate σ (y g₀ : LS) := by
      rw [hg']
      exact (conjugate_series σ _).symm
    rw [hy',← map_pow,hy]
    exact inside_shift ι r t hr M d σ τ hτ
  obtain ⟨Ω,_,_,_,_,_,ψ,Y,hψ,hY,hΩ⟩ := adjoinSquareField ι (fun g => (y g : LS)) hall
  have hy₂ : Y g₀ ^ 2 = algebraMap Z Ω (∏ j, (r (d j) - algebraMap AA Z (M (d j)).a)) := by
    apply (show Function.Injective ψ from ψ.injective)
    rw [map_pow,hY,hψ,hy,map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_sub,hr,ι.commutes]
  obtain ⟨s,hu,hx⟩ := he.1
  have hphys : PhysicalSeries x z u v r Y ψ.toRingHom s (Sum.elim t y) := by
    refine ⟨fun c => (ψ.commutes c).trans (LaurentSeries.algebraMap_apply AA c), ?_, ?_,hx,?_⟩
    · exact (hψ _).trans ((hι _).trans he.2)
    · exact (hψ _).trans ((hι _).trans hu)
    · rintro (j|g)
      · exact (hψ (r j)).trans (hr j)
      · exact hY g
  exact h.windowConjugates mit htop hd hL hH hg M r hr₂ hZ d hin i Y g₀ hy₂ hΩ
    hlist hp hJ hm hphys hs hdesc horbit

#print axioms PointedPlane.windowInside
end
end Buchi.S4
