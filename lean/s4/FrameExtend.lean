import FrameMain
import TransportPlaneSection

open Module Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
open MordellPlaneCurves.AbcStatement IntermediateField
namespace Buchi.S4.Window.NF
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {E K : IntermediateField ℚ AA} [NumberField E] [NumberField K]
    {n : ℕ} {l : ℝ} {D : Type} [Field D] [Algebra AA D]

theorem height_inclusion (j : E ≤ K) (a : E) :
    absoluteLogHeight (IntermediateField.inclusion j a) = absoluteLogHeight a := by
  let _ := (IntermediateField.inclusion j).toRingHom.toAlgebra
  exact RR.heightTransfer (K := K) a

theorem NumeratorData.extend (j : E ≤ K) {N : Fin n → Polynomial E}
    (h : NumeratorData N l) :
    NumeratorData (fun i => (N i).map (IntermediateField.inclusion j).toRingHom) l := by
  refine ⟨fun i => natDegree_map_le.trans (h.1 i), fun i k hk => ?_⟩
  rw [coeff_map]
  exact (height_inclusion j _).trans_le (h.2 i k hk)

namespace RR
omit [NumberField E] [NumberField K] in
theorem extend_section (j : E ≤ K) (A : ℤ) (q : Fin n → Polynomial ℤ)
    (u v : D) (N : Fin n → Polynomial E) :
    sectionValue A q v u (fun i => (N i).map (IntermediateField.inclusion j).toRingHom) =
      sectionValue A q v u N := by
  have hc : K.val.toRingHom.comp (IntermediateField.inclusion j).toRingHom = E.val.toRingHom := rfl
  have hs (i : Fin n) : (scaledOver E A q i).map (IntermediateField.inclusion j).toRingHom =
      scaledOver K A q i := by
    rw [scaledOver,scaledOver,Polynomial.map_mul,Polynomial.map_C,map_pow,map_intCast,
      Polynomial.map_map,show (IntermediateField.inclusion j).toRingHom.comp (algebraMap ℤ E) = algebraMap ℤ K
        from Subsingleton.elim _ _]
  have hg : (planeGram (scaledOver E A q)).det.map (IntermediateField.inclusion j).toRingHom =
      (planeGram (scaledOver K A q)).det :=
    (map_gram_det (mapRingHom (IntermediateField.inclusion j).toRingHom) (scaledOver E A q)).trans
      (congrArg (fun p => (planeGram p).det) (funext hs))
  simp only [sectionValue,← hg,Polynomial.map_map,hc]

#print axioms extend_section
end RR
end
end Buchi.S4.Window.NF
