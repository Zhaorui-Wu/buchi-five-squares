import RootFieldExact

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Module
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} {e : D →ₐ[AA] LaurentSeries AA}

/-- The only remaining arithmetic obstruction once one controlled
marked formula is available. No arbitrary enlargement of the field. -/
def Wild (E : IntermediateField ℚ AA) (r w : PS) (l : ℝ) : Prop :=
  let K := E ⊔ ℚ⟮firstNonzero r, firstNonzero w⟯
  ∃ _ : NumberField K, finrank ℚ K ≤ 24*B ∧
    (B:ℝ)^76*l < Real.log |(NumberField.discr K:ℝ)| ∧ ¬ SmallRootBasis K l

theorem PointedPlane.forces_wild [FiniteDimensional ℚ E] {H : ℕ}
    (h : PointedPlane P x z u v) (mit : MordellPlaneCurves.Statement)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ L (Real.log H)) (hH : (H:ℤ) ≤ z)
    (hg : genusImpl AA D = 1) (hh : tower 216 ≤ H)
    (m : Mark AA D) (hp : m.q.valuationIdentity v < 0)
    (hm : PlaneMark P u v (L (Real.log H)) m)
    (hf : MarkFormula E P u v m) (hE : finrank ℚ E ≤ 6*B) :
    ∃ (ι : D →ₐ[AA] LaurentSeries AA) (r w : PS), PhysicalChart x z u v ι ∧
      TwoRoots ι m r w ∧ Wild E r w (L (Real.log H)) := by
  obtain ⟨ι,he⟩ := h.chart
  obtain ⟨_,r,w,_,_,_,ht,_,_⟩ := hf.rootField hE he hp
  refine ⟨ι,r,w,he,ht,?_⟩
  obtain ⟨hnum,hdeg⟩ := rootField_finite hf he ht
  have hbound : finrank ℚ (rootField E r w) ≤ 24*B :=
    hdeg.trans ((Nat.mul_le_mul_left 4 hE).trans_eq (by rw [← Nat.mul_assoc]))
  obtain ⟨hle,hr,hw⟩ := rootField_le.mp
    (show rootField E r w ≤ rootField E r w from le_rfl)
  have hno := fun hs => hh.not_gt (h.windowEither mit htop hd hL hH hg he m hp hm ht
    (hle hf.1) hr hw hbound hs)
  unfold Wild
  rw [← rootField_eq hf.1 (hf.first_coeff he ht.1) ht.2]
  exact ⟨hnum,hbound,lt_of_not_ge fun hD => hno (.inl hD),fun hb => hno (.inr hb)⟩

#print axioms PointedPlane.forces_wild
end
end Buchi.S4
