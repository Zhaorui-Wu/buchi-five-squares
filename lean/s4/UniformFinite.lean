import Uniformizable
import TraceRankCharts
import MarkGermRegular

open AlgebraicFunctionFields.V Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [Algebra AA D] {u v : D}

/-- A polynomial of positive order in a regular parameter has zero
residue when evaluated at the center of that parameter. -/
private theorem uniform_origin (p : valuationSubringInProof AA D)
    (ι : D →ₐ[AA] LaurentSeries AA)
    (ho : ∀ a ≠ 0, (ι a).order = p.valuationIdentity a)
    {s : PowerSeries AA} (hv : ι v = emb s) (Δ : Polynomial AA)
    (hΔ : 0 < p.valuationIdentity (aeval v Δ)) :
    Δ.eval s.constantCoeff = 0 := by
  have hn : aeval v Δ ≠ 0 := by
    intro h
    simp [h,valuationSubringInProof.valuationIdentity] at hΔ
  have hh (c : AA) : algebraMap AA AA c = c := rfl
  have he : ι (aeval v Δ) = emb (aeval s Δ) := by
    simp only [aeval_eq_sum_range,Algebra.smul_def,map_sum,map_mul,map_pow,ι.commutes,
      hv,PowerSeries.algebraMap_apply,HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply,hh]
  have h : 0 < (emb (aeval s Δ)).order := by rw [← he,ho _ hn]; exact hΔ
  have hc := HahnSeries.coeff_eq_zero_of_lt_order h
  change ((aeval s Δ : PowerSeries AA) : LaurentSeries AA).coeff (↑(0:ℕ)) = 0 at hc
  rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  simpa only [aeval_eq_sum_range,Algebra.smul_def,PowerSeries.algebraMap_apply,
    map_sum,map_mul,map_pow,PowerSeries.constantCoeff_C,Polynomial.eval_eq_sum_range,hh] using hc

variable [submoduleInProof_4 AA D] {P : MvPolynomial (Fin 2) ℤ} {x z : ℤ}

/-- At a finite exceptional point use a root of v minus its residue
as local parameter. The scaled ordinate is integral over AA[v]. -/
theorem PointedPlane.uniform_finite (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (E : IntermediateField ℚ AA)
    (p : valuationSubringInProof AA D) (hv : 0 ≤ p.valuationIdentity v)
    (hd : 0 < p.valuationIdentity (aeval v ((polarDet P E).map E.val.toRingHom)))
    (hu : Uniformizable AA D) :
    ∃ b : Row AA, ChartAt P u v (AlgHom.id (↥E) AA) p b := by
  let α := p.ev v
  let w := v - algebraMap AA D α
  have hn : w ≠ 0 := sub_ne_zero.mpr (fun he =>
    transcendentalIffRange.mp h.trans_v ⟨α,he.symm⟩)
  have hw : 0 < p.valuationIdentity w :=
    (p.valuationIdentityPos hn).mpr (p.specMapIdentity ((p.vAddIffValuation _).mp hv))
  obtain ⟨ι,ho,hι⟩ := hu p w hw
  let d := (p.valuationIdentity w).toNat
  have hp : 0 < d := by unfold d; omega
  let s : PowerSeries AA := PowerSeries.C α + PowerSeries.X^d
  have hs : ι v = emb s := by
    change ι (v - algebraMap AA D α) = emb (PowerSeries.X^d) at hι
    rw [map_sub,ι.commutes,LaurentSeries.algebraMap_apply] at hι
    rw [sub_eq_iff_eq_add.mp hι,add_comm]
    simp only [s,map_add,HahnSeries.ofPowerSeries_C]
  have hr : aeval α (polarDet P E) = 0 := by
    have hz : s.constantCoeff = α := by simp [s,hp.ne']
    have h0 := uniform_origin p ι ho hs _ hd
    rw [hz,Polynomial.eval_map] at h0
    exact h0
  let _ : Algebra (Polynomial AA) D := (aeval (R := AA) v).toRingHom.toAlgebra
  have hev : ∀ g, algebraMap (Polynomial AA) D g = aeval v g := fun _ => rfl
  have hc (c : AA) : ι (algebraMap AA D c) = HahnSeries.C c := by
    rw [ι.commutes,LaurentSeries.algebraMap_apply]
  have hi := integralAt_plane _ (scaledRelation _ (h.power ht).2.1
    (planeEquation P u v ht h.generic))
  obtain ⟨t,hτ⟩ := germ_regular ι.toRingHom hc hs hev (hi _ hev)
  let b : Row AA := ⟨some α,d,0,t⟩
  have hb : b.extend (AlgHom.id (↥E) AA).toRingHom = b := by simp [b,Row.extend]
  refine ⟨b,ι,ho,?_,?_,hp,Int.toNat_of_nonneg hw.le,hr⟩
  · rw [hb]
    simpa only [b,Row.abscissa,Row.scale,Option.elim_some,map_one,one_mul] using hs.symm
  · rw [hb]
    simpa only [b,Row.scale,Option.elim_some,map_one,one_mul] using! hτ.symm

#print axioms PointedPlane.uniform_finite
end
end Buchi.S4
