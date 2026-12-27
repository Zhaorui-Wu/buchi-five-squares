import GeometricFrame
import PlaneFramePole

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

theorem frame_height_window (hd : P.totalDegree ≤ B)
    {l : ℝ} (hL : 1 + coeffLogSup P + 3*(B:ℝ)^2 ≤ l) {t : ℕ}
    (ht : t ≤ P.totalDegree+1) (hd' : (planeFrame t P).totalDegree = P.totalDegree)
    (hpos : 0 < P.totalDegree) : 1 + coeffLogSup (planeFrame t P) ≤ l := by
  let Q := planeFrame t P
  have hn : Q ≠ 0 := by
    intro h
    change Q.totalDegree = _ at hd'
    rw [h,totalDegree_zero] at hd'
    exact hpos.ne hd'
  obtain ⟨e,he,hs⟩ := Finset.exists_mem_eq_sup Q.support
    (MvPolynomial.support_nonempty.mpr hn) (fun e => (Q.coeff e).natAbs)
  have he' : 0 < (Q.coeff e).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp he)
  change 1 + coeffLogSup Q ≤ l
  have hc := planeFrame_height P B (coeffLogSup P) hd (NF.planeCoeffHeight P le_rfl) t ht e
  rw [coeffLogSup,hs,max_eq_left he']
  have hu : Real.log ((Q.coeff e).natAbs:ℝ) ≤ coeffLogSup P+3*(B:ℝ)^2 := by
    apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr he')).mpr
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hc
  linarith only [hu,hL]

#print axioms frame_height_window
end
end Buchi.S4
