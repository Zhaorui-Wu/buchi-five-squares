import MarkGermRegularLift
import PrimitiveSources

open IntermediateField AlgebraicFunctionFields.V
namespace Buchi.S4.Window
noncomputable section

variable {k R Z Ω I J Γ : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field R] [Algebra k R] [submoduleInProof_4 k R]
  [Field Z] [Algebra k Z] [Algebra R Z] [IsScalarTower k R Z]
  [Field Ω] [Algebra k Ω] [Algebra Z Ω] [IsScalarTower k Z Ω]
  {a : R} {s : PowerSeries k}

/-- Lift the original germ through all first radicals. Each resulting
    shifted radical has a power series square root for its actual sign. -/
theorem marked_germ_layer (D : J → Mark k R) (v : J → Z)
    (hv : ∀ j, v j ^ 2 = algebraMap R Z (D j).first)
    (hg : adjoin R (Set.range v) = ⊤)
    (ι : R →+* LaurentSeries k) (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (ha : ι a = HahnSeries.ofPowerSeries ℤ k s)
    (hp : ∀ j, (D j).q.valuationIdentity a < 0) :
    ∃ (φ : Z →+* LaurentSeries k) (u t : J → PowerSeries k),
      (∀ x : R, φ (algebraMap R Z x) = ι x) ∧
      (∀ j, φ (v j) = HahnSeries.ofPowerSeries ℤ k (u j)) ∧
      ∀ j, HahnSeries.ofPowerSeries ℤ k ((t j)^2) =
        φ (v j - algebraMap k Z (D j).a) := by
  obtain ⟨φ,u,hφ,hu⟩ := extend_germs ι v hg (by
    intro j
    obtain ⟨w,hw⟩ := (D j).germ_first_root ι hι ha (hp j)
    exact ⟨(D j).first,w,hv j,hw⟩)
  have hts (j) : ∃ t : PowerSeries k, t^2 = u j - PowerSeries.C (D j).a := by
    apply (D j).germ_second_root ι hι ha (hp j)
    rw [map_pow,← hu,← map_pow,hv,hφ]
  choose t ht using hts
  refine ⟨φ,u,t,hφ,hu,fun j => ?_⟩
  rw [ht,map_sub,HahnSeries.ofPowerSeries_C,map_sub,hu,
    IsScalarTower.algebraMap_apply k R Z,hφ,hι]

variable [Fintype I]

theorem marked_germ_tower (D : J → Mark k R) (v : J → Z)
    (hv : ∀ j, v j ^ 2 = algebraMap R Z (D j).first)
    (hg : adjoin R (Set.range v) = ⊤)
    (w : Γ → Ω) (hw : adjoin Z (Set.range w) = ⊤)
    (d : Γ → I → J)
    (hw₂ : ∀ g, w g ^ 2 = algebraMap Z Ω
      (∏ i, (v (d g i) - algebraMap k Z (D (d g i)).a)))
    (ι : R →+* LaurentSeries k) (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (ha : ι a = HahnSeries.ofPowerSeries ℤ k s)
    (hp : ∀ j, (D j).q.valuationIdentity a < 0) :
    ∃ (ψ : Ω →+* LaurentSeries k) (u : J → PowerSeries k) (t : Γ → PowerSeries k),
      (∀ x : R, ψ (algebraMap Z Ω (algebraMap R Z x)) = ι x) ∧
      (∀ c : k, ψ (algebraMap k Ω c) = HahnSeries.C c) ∧
      (∀ j, ψ (algebraMap Z Ω (v j)) = HahnSeries.ofPowerSeries ℤ k (u j)) ∧
      ∀ g, ψ (w g) = HahnSeries.ofPowerSeries ℤ k (t g) := by
  obtain ⟨φ,u,t,hφ,hu,ht⟩ := marked_germ_layer D v hv hg ι hι ha hp
  obtain ⟨ψ,w',hψ,hw'⟩ := extend_germs φ w hw (by
    intro g
    refine ⟨_,∏ i, t (d g i),hw₂ g,?_⟩
    rw [← Finset.prod_pow,map_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => ht (d g i))
  refine ⟨ψ,u,w',fun x => (hψ _).trans (hφ _),fun c => ?_,
    fun j => (hψ _).trans (hu _),hw'⟩
  rw [IsScalarTower.algebraMap_apply k Z Ω,IsScalarTower.algebraMap_apply k R Z,hψ,hφ,hι]

#print axioms marked_germ_tower
end
end Buchi.S4.Window
