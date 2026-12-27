import GeometricFrame
import ParamInvariant
import ParamFixedGraph
import GenusZeroParameter
open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3

def PhysicalChart (x z : ℤ) (u v : D) (e : D →ₐ[AA] LaurentSeries AA) : Prop :=
  (∃ s : PowerSeries ℚ, e u = rationalGerm s ∧ s.constantCoeff = x) ∧
  e v = rationalGerm (PowerSeries.C (z:ℚ) + PowerSeries.X)

theorem PointedPlane.chart (h : PointedPlane P x z u v) :
    ∃ e : D →ₐ[AA] LaurentSeries AA, PhysicalChart x z u v e := by
  obtain ⟨ι,s,hι,hu,hs,hv⟩ := h.expansion
  let e : D →ₐ[AA] LaurentSeries AA :=
    { ι with commutes' := fun c => by rw [LaurentSeries.algebraMap_apply]; exact hι c }
  exact ⟨e,⟨s,hu,hs⟩,hv⟩

variable {e : D →ₐ[AA] LaurentSeries AA}

theorem PhysicalChart.localParameter (he : PhysicalChart x z u v e) :
    HahnSeries.single (1:ℤ) (1:AA) ∈ AA⟮e u,e v⟯ := by
  have hv : rationalGerm (PowerSeries.C (z:ℚ) + PowerSeries.X) ∈ AA⟮e u,e v⟯ := by
    rw [← he.2]; exact subset_adjoin AA _ (by simp)
  change HahnSeries.ofPowerSeries ℤ AA
    (PowerSeries.map (algebraMap ℚ AA) (PowerSeries.C (z:ℚ) + PowerSeries.X)) ∈ AA⟮e u,e v⟯ at hv
  simp only [map_add,PowerSeries.map_C,PowerSeries.map_X,HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X] at hv
  have hc := (AA⟮e u,e v⟯).algebraMap_mem (algebraMap ℚ AA (z:ℚ))
  rw [LaurentSeries.algebraMap_apply] at hc
  have h := (AA⟮e u,e v⟯).sub_mem hv hc
  rwa [add_sub_cancel_left] at h

theorem PointedPlane.normalized (h : PointedPlane P x z u v)
    (he : PhysicalChart x z u v e) (hg : genusImpl AA D = 0) :
    ∃ r : D, AA⟮r⟯ = ⊤ ∧ (e r).order = -1 ∧
      (e r).coeff (-1) = 1 ∧ (e r).coeff 0 = 0 ∧ AA⟮e r⟯ = AA⟮e u,e v⟯ := by
  obtain ⟨q,_⟩ := exists_projection_pole h.trans_v
  obtain ⟨r,_,_,_,hr⟩ := genusZeroGenerator q hg
  have hu : (⊤ : IntermediateField AA D).map e = AA⟮e u,e v⟯ := by
    rw [← h.gen,adjoin_map,Set.image_insert_eq,Set.image_singleton]
  have hgen (a : D) : (AA⟮a⟯).map e = AA⟮e a⟯ := by rw [adjoin_map,Set.image_singleton]
  obtain ⟨t,ht,ho,hc,hc'⟩ := param_normalize
    (show AA⟮e r⟯ = AA⟮e u,e v⟯ by rw [← hgen,hr,hu]) he.localParameter
  have hmem : t ∈ (⊤ : IntermediateField AA D).map e := by
    rw [hu,← ht]
    exact subset_adjoin AA _ (by simp)
  obtain ⟨a,_,rfl⟩ := hmem
  refine ⟨a,?_,ho,hc,hc',ht⟩
  apply IntermediateField.map_injective e
  rw [hgen,hu]; exact ht

#print axioms PointedPlane.normalized
end
end Buchi.S4
