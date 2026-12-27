import FrameExtend

open Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF
noncomputable section
local notation "AA" => AlgebraicNumbers

/-- Descend the numerator to any intermediate field containing its
    coefficients. Injectivity preserves degree and absolute height. -/
theorem NumeratorData.restrict {E K : IntermediateField ℚ AA} [NumberField E] [NumberField K]
    {n : ℕ} {l : ℝ} (j : K ≤ E) {N : Fin n → Polynomial E}
    (hN : NumeratorData N l) (hs : ∀ i t, (((N i).coeff t) : AA) ∈ K) :
    ∃ M : Fin n → Polynomial K, NumeratorData M l ∧
      ∀ i, (M i).map (IntermediateField.inclusion j).toRingHom = N i := by
  let φ := (IntermediateField.inclusion j).toRingHom
  have liftsN (i : Fin n) : ∃ Q : Polynomial K, Q.map φ = N i := by
    rw [← mem_lifts,lifts_iff_coeff_lifts]
    intro t
    exact ⟨⟨_,hs i t⟩,rfl⟩
  choose M hM using liftsN
  refine ⟨M,⟨fun i => ?_,fun i t ht => ?_⟩,hM⟩
  · rw [← natDegree_map_eq_of_injective φ.injective,hM]
    exact hN.1 i
  · have h := hN.2 i t ht
    rw [← hM,coeff_map] at h
    exact (height_inclusion j _).symm.trans_le h

#print axioms NumeratorData.restrict
end
end Buchi.S4.Window.NF
