import MarkGermRegularTower

open IntermediateField AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window
noncomputable section
local notation "K" => AlgebraicNumbers

variable {R Z Ω I J Γ : Type}
  [Field R] [Algebra K R] [submoduleInProof_4 K R]
  [Field Z] [Algebra K Z] [Algebra R Z] [IsScalarTower K R Z]
  [Field Ω] [Algebra K Ω] [Algebra Z Ω] [IsScalarTower K Z Ω]
  [Fintype I]

/-- The Laurent embedding and regularity of all plane sources in
    windowFromRadicals follow from the two rational original germs.
    The hypothesis on conjugates here is precisely the permutation
    hypothesis used for the geometric family, not one about series. -/
theorem marked_source_germs (D : J → Mark K R) (v : J → Z)
    (hv : ∀ j, v j ^ 2 = algebraMap R Z (D j).first)
    (hE : adjoin R (Set.range v) = ⊤)
    (d : I → J)
    {η : Ω} (hη : η ^ 2 = algebraMap Z Ω (∏ j, (v (d j) - algebraMap K Z (D (d j)).a)))
    (σ : Γ → Ω ≃+* Ω)
    (hX : adjoin Z (Set.range fun g => σ g η) = ⊤)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (D (τ j)).q = (D (τ j')).q → (D j).q = (D j').q) ∧
      ∀ j, σ g (algebraMap Z Ω (v j - algebraMap K Z (D j).a)) =
        algebraMap Z Ω (v (τ j) - algebraMap K Z (D (τ j)).a))
    (ι : R →+* LaurentSeries K) (hι : ∀ c : K, ι (algebraMap K R c) = HahnSeries.C c)
    {a r : R} {s t : PowerSeries ℚ} (ha : ι a = rationalGerm s) (hr : ι r = rationalGerm t)
    (hp : ∀ j, (D j).q.valuationIdentity a < 0) :
    ∃ (ψ : Ω →+* LaurentSeries K) (w : Option (J ⊕ Γ) → PowerSeries K),
      (∀ c : K, ψ (algebraMap K Ω c) = HahnSeries.C c) ∧
      ψ (algebraMap Z Ω (algebraMap R Z a)) = rationalGerm s ∧
      (∀ x : R, ψ (algebraMap Z Ω (algebraMap R Z x)) = ι x) ∧
      w none = PowerSeries.map (algebraMap ℚ K) t ∧
      ∀ j, ψ (planeSources r v (fun g => σ g η) j) = HahnSeries.ofPowerSeries ℤ K (w j) := by
  choose τ _ hτ using hσ
  have he (g : Γ) : σ g η ^ 2 = algebraMap Z Ω (∏ i, (v (τ g (d i)) -
      algebraMap K Z (D (τ g (d i))).a)) := by
    rw [← map_pow,hη,map_prod,map_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => hτ g (d i)
  obtain ⟨ψ,u,U,hψ,hc,hu,hU⟩ := marked_germ_tower D v hv hE (fun g => σ g η) hX
    (fun g i => τ g (d i)) he ι hι (s := PowerSeries.map (algebraMap ℚ K) s) ha hp
  let w : Option (J ⊕ Γ) → PowerSeries K
    | none => PowerSeries.map (algebraMap ℚ K) t
    | some (.inl j) => u j
    | some (.inr g) => U g
  refine ⟨ψ,w,hc,(hψ _).trans ha,hψ,rfl,?_⟩
  rintro (_| (j|g))
  · exact (hψ _).trans hr
  · exact hu j
  · exact hU g

#print axioms marked_source_germs
end
end Buchi.S4.Window
