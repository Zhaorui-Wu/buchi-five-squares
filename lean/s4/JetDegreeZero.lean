import JetCost
import JetRigid
import JetAlgebraic

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {E : IntermediateField ℚ AA} [Algebra E K] {p : Fin n → Polynomial E} {b : Row K}

omit [NumberField K] in
theorem Row.LocalEquation.constant_of_zero (h : b.LocalEquation p)
    (hd : localDegree p b.origin = 0) :
    b.ordinate = PowerSeries.C b.ordinate.constantCoeff := by
  apply series_constant
  apply series_algebraic _ (fun i : Fin n => (localPlane p b.origin i).coeff 0)
  have hc (i : Fin n) : Polynomial.aeval (PowerSeries.X^b.e) (localPlane p b.origin i) =
      PowerSeries.C ((localPlane p b.origin i).coeff 0) := by
    have hi : (localPlane p b.origin i).natDegree ≤ localDegree p b.origin :=
      Finset.le_sup (f := fun j => (localPlane p b.origin j).natDegree) (Finset.mem_univ i)
    nth_rw 1 [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hi.trans hd.le))]
    rw [aeval_C]
    rfl
  unfold Row.LocalEquation at h
  simp_rw [hc] at h
  exact h

theorem Row.LocalEquation.puiseux_zero (h : b.LocalEquation p)
    (hn : 0 < n) (he : 0 < b.e) (hd : localDegree p b.origin = 0) :
    b.Puiseux p := by
  refine h.flat hn he fun i hi _ => ?_
  rw [h.constant_of_zero hd]
  simp [PowerSeries.coeff_C, hi.ne']

#print axioms Row.LocalEquation.puiseux_zero
end Buchi.S4.Window.NF.RR
