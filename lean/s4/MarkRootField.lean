import MarkFormula
import GermQuadratic
import PhysicalConjugate
import MarkTransport

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3 Module
variable {e : D →ₐ[AA] LaurentSeries AA} {E : IntermediateField ℚ AA}

def TwoRoots (e : D →ₐ[AA] LaurentSeries AA) (m : Mark AA D)
    (r w : PowerSeries AA) : Prop :=
  HahnSeries.ofPowerSeries ℤ AA (r^2) = e m.first ∧
  w^2 = r - PowerSeries.C m.a

theorem MarkFormula.rootField [FiniteDimensional ℚ E] {m : Mark AA D}
    (hm : MarkFormula E P u v m) (hd : finrank ℚ E ≤ 6*B)
    (he : PhysicalChart x z u v e) (hp : m.q.valuationIdentity v < 0) :
    ∃ (K : IntermediateField ℚ AA) (r w : PowerSeries AA),
      E ≤ K ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 24*B ∧ TwoRoots e m r w ∧
      (∀ n, PowerSeries.coeff n r ∈ K) ∧ ∀ n, PowerSeries.coeff n w ∈ K := by
  have hι (c : AA) : e.toRingHom (algebraMap AA D c) = HahnSeries.C c := by
    change e _ = _
    rw [e.commutes,LaurentSeries.algebraMap_apply]
  have hv : e.toRingHom v = HahnSeries.ofPowerSeries ℤ AA
      (PowerSeries.map (algebraMap ℚ AA) (PowerSeries.C (z:ℚ)+PowerSeries.X)) := he.2
  obtain ⟨r,hr⟩ := m.germ_first_root e.toRingHom hι hv hp
  obtain ⟨w,hw⟩ := m.germ_second_root e.toRingHom hι hv hp r hr
  obtain ⟨K,hle,hf,hdeg,ht,hu⟩ :=
    germQuartic E r w m.a hm.1 (hm.first_coeff he hr) hw
  exact ⟨K,r,w,hle,hf,hdeg.trans ((Nat.mul_le_mul_left 4 hd).trans_eq
    (by rw [← Nat.mul_assoc])),⟨hr,hw⟩,ht,hu⟩

#print axioms MarkFormula.rootField
end
end Buchi.S4
