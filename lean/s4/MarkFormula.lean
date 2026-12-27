import SectionDescent
import GeometricGerm
import RadicalJets

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3 Buchi.S4.Window.NF
variable {e : D →ₐ[AA] LaurentSeries AA} {E : IntermediateField ℚ AA}

/-- One common field for the formula, not separate degree
bounds for the coefficients. There are no local parameters here. -/
def MarkFormula (E : IntermediateField ℚ AA) (P : Plane) (u v : D) (m : Mark AA D) : Prop :=
  m.a ∈ E ∧ ∃ (N : Fin (P.degreeOf 0) → Polynomial E) (a b : E),
    m.x = algebraMap AA D (a:AA) * RR.sectionValue (planeA P) (planeQ P) v u N +
      algebraMap AA D (b:AA)

theorem MarkFormula.fixed_first {m : Mark AA D} (hm : MarkFormula E P u v m)
    (he : PhysicalChart x z u v e) (σ : AA ≃ₐ[E] AA) :
    conjugate (σ.restrictScalars ℚ) (e m.first) = e m.first := by
  obtain ⟨ha,N,a,b,hx⟩ := hm
  have hfix (c : E) : (σ.restrictScalars ℚ) (c:AA) = (c:AA) := σ.commutes c
  have hf : (σ.restrictScalars ℚ) m.a = m.a := hfix ⟨_,ha⟩
  simp only [Mark.first,hx,map_mul,map_add,e.commutes,conjugate_const,
    he.fixed_section σ,hfix,hf]

theorem MarkFormula.first_coeff {m : Mark AA D} (hm : MarkFormula E P u v m)
    (he : PhysicalChart x z u v e) {f : PowerSeries AA}
    (hf : HahnSeries.ofPowerSeries ℤ AA f = e m.first) (n : ℕ) :
    PowerSeries.coeff n f ∈ E := by
  have hb : PowerSeries.coeff n f ∈ Set.range (algebraMap E AA) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have h := hm.fixed_first he σ
    rw [← hf] at h
    have h' := congrArg (fun r : LaurentSeries AA => r.coeff (n:ℤ)) h
    change (conjugate (σ.restrictScalars ℚ) (f : LaurentSeries AA)).coeff (n:ℤ) =
      (f : LaurentSeries AA).coeff (n:ℤ) at h'
    rw [conjugate_coeff,LaurentSeries.coeff_coe_powerSeries] at h'
    exact h'
  obtain ⟨y,hy⟩ := hb
  rw [← hy]; exact y.2

#print axioms MarkFormula.first_coeff
end
end Buchi.S4
