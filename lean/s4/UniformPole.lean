import Uniformizable
import TraceRankCharts
import MarkGermRegular

open AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

/-- At a pole of the projection use its reciprocal as the distinguished
    local power. The reversed monic equation makes the normalized ordinate
    integral over the inverse chart, hence a power series in the same germ. -/
theorem PointedPlane.uniformPole (h : PointedPlane P x z u v) (hu : Uniformizable AA D)
    (ht : P.degreeOf 0 = P.totalDegree) (E : IntermediateField ℚ AA)
    (p : valuationSubringInProof AA D) (hp : p.valuationIdentity v < 0) :
    ∃ b : Row AA, ChartAt P u v (AlgHom.id (↥E) AA) p b := by
  have hi : p.valuationIdentity v⁻¹ = -p.valuationIdentity v := by
    rw [← zpow_neg_one,p.valuationIdentityIdentity,neg_one_mul]
  have he : 0 < p.valuationIdentity v⁻¹ := hi.symm ▸ neg_pos.mpr hp
  let e := (p.valuationIdentity v⁻¹).toNat
  obtain ⟨ι,ho,hι⟩ := hu p v⁻¹ he
  have hc (c : AA) : ι (algebraMap AA D c) = HahnSeries.C c := by
    rw [ι.commutes,LaurentSeries.algebraMap_apply]
  have hv := h.trans_v.ne_zero
  have hr := scaledRelation (planeQ P) (h.power ht).2.1 (planeEquation P u v ht h.generic)
  have hx := integralAt_reverse _ hv (scaledDegrees _ (planeQ_degree P ht)) hr
  let _ : Algebra (Polynomial AA) D :=
    (Polynomial.aeval (R := AA) v⁻¹).toRingHom.toAlgebra
  have hev : ∀ q, algebraMap (Polynomial AA) D q = Polynomial.aeval v⁻¹ q := fun _ => rfl
  obtain ⟨f,hf⟩ := germ_regular ι.toRingHom hc hι hev (hx _ hev)
  change ι (v⁻¹ * ((planeA P:D)*u)) = HahnSeries.ofPowerSeries ℤ AA f at hf
  let b : Row AA := ⟨none,e,0,f⟩
  have hb : b.extend (AlgHom.id (↥E) AA).toRingHom = b := by simp [b,Row.extend]
  refine ⟨b,ι,ho,?_,?_,?_⟩
  · rw [hb]
    change HahnSeries.ofPowerSeries ℤ AA 1 =
      HahnSeries.ofPowerSeries ℤ AA (PowerSeries.X^e) * ι v
    rw [map_one,← hι,← map_mul,inv_mul_cancel₀ hv,map_one]
  · rw [hb]
    change HahnSeries.ofPowerSeries ℤ AA f =
      HahnSeries.ofPowerSeries ℤ AA (PowerSeries.X^e) * ι ((planeA P:D)*u)
    rw [← hf,map_mul,hι]
  · exact ⟨show 0 < e by omega,(Int.toNat_of_nonneg he.le).trans hi⟩

#print axioms PointedPlane.uniformPole
end
end Buchi.S4
