import MarkRootField
import PhysicalOmega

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
local notation "Gal" => (AA ≃ₐ[ℚ] AA)
local notation "PS" => PowerSeries AA
local notation "liftPS" => HahnSeries.ofPowerSeries ℤ AA

variable {e : D →ₐ[AA] LaurentSeries AA}
  (h : PointedPlane P x z u v) (he : PhysicalChart x z u v e)

def PhysicalChart.markConj (m : Mark AA D) (σ : Gal) : Mark AA D :=
  m.transport σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ)

theorem PhysicalChart.markConj_first (m : Mark AA D) (σ : Gal) :
    e (he.markConj h m σ).first = conjugate σ (e m.first) := by
  rw [markConj,Mark.transport_first,he.conjD_apply]

theorem PhysicalChart.markConj_pole (m : Mark AA D)
    (hp : m.q.valuationIdentity v < 0) (σ : Gal) :
    (he.markConj h m σ).q.valuationIdentity v < 0 := by
  have ho := transportPlace_order σ.toRingEquiv (he.conjD h σ)
    (he.conjD_const h σ) m.q v
  rw [he.conjD_v] at ho
  exact ho.trans_lt hp

theorem Mark.same_q {a b : Mark AA D} (hf : a.first = b.first) : a.q = b.q := by
  by_contra hn
  have hx := b.regular a.q hn
  rw [← b.valFirst,← hf,a.valFirst,a.pole] at hx
  norm_num at hx

theorem TwoRoots.conj {m : Mark AA D} {r w : PS} (ht : TwoRoots e m r w) (σ : Gal) :
    TwoRoots e (he.markConj h m σ)
      (PowerSeries.map σ.toRingEquiv.toRingHom r)
      (PowerSeries.map σ.toRingEquiv.toRingHom w) := by
  constructor
  · rw [← map_pow,← conjugate_series,ht.1,he.markConj_first]
  · rw [← map_pow,ht.2,map_sub,PowerSeries.map_C]; rfl

theorem PhysicalChart.markConj_q {a b : Mark AA D}
    (σ : Gal) (hf : e b.first = conjugate σ (e a.first)) :
    b.q = transportPlace σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ) a.q := by
  change b.q = (he.markConj h a σ).q
  apply Mark.same_q
  apply (show Function.Injective e from e.injective)
  rw [he.markConj_first,hf]

#print axioms TwoRoots.conj
#print axioms PhysicalChart.markConj_q
end
end Buchi.S4
