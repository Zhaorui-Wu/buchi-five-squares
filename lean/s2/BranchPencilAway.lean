import BranchPencilCubic
import BranchPencil
import BranchRRAway

open AlgebraicFunctionFields.V Module MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch Buchi.S2.FourKind
open scoped Classical
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [CharZero D] [Algebra AA D] [submoduleInProof_4 AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
  {P : ↥T → FourBranch AA}

/-- Simultaneous choice of the shearing parameter and of the determinantal
representation, with nonvanishing on the four-root curve. -/
theorem BranchList.pencil_away (h : BranchList b T P) (r : FourKind) (a c d e : Mark)
    (hw : FourWindow r a.1 c.1 d.1 e.1) (hp : 0 < degree P) :
    ∃ (t : AA) (U : Dv AA D)
      (w : Basis (Fin (planeDivisor b a c d e).degree.toNat) AA
        (pImpl (planeDivisor b a c d e+U)))
      (A B : Matrix (Fin (planeDivisor b a c d e).degree.toNat)
        (Fin (planeDivisor b a c d e).degree.toNat) AA),
      planeDivisor b a c d e = -(natDegreeBound AA (markValue b c - markValue b a) ⊓
        natDegreeBound AA (markValue b d - markValue b a +
          algebraMap AA D t * (markValue b e - markValue b a))) ∧
      markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a) ≠ 0 ∧
      markValue b c - markValue b a ≠ 0 ∧
      markValue b e - markValue b a ∈ pImpl (planeDivisor b a c d e) ∧
      U.degree = (genusImpl AA D : ℤ) - 1 ∧ pImpl U = ⊥ ∧
      (∀ j, (markValue b e - markValue b a) * (w j).val =
        (markValue b c - markValue b a) * (∑ i, algebraMap AA D (A i j) * (w i).val) +
        (markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a)) *
          (∑ i, algebraMap AA D (B i j) * (w i).val)) ∧
      Away r (onRoots t a.2 c.2 d.2 e.2 (rrMatrix A B).det) := by
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hac : a.1 ≠ c.1 := by rcases hw with h|h <;> omega
  have had : a.1 ≠ d.1 := by rcases hw with h|h <;> omega
  have hae : a.1 ≠ e.1 := by rcases hw with h|h <;> omega
  have hcd : c.1 ≠ d.1 := by rcases hw with h|h <;> omega
  have hce : c.1 ≠ e.1 := by rcases hw with h|h <;> omega
  have hde : d.1 ≠ e.1 := by rcases hw with h|h <;> omega
  obtain ⟨t,U,w,A,B,hs,hg,hf,hh,hd,hu,he⟩ := h.pencil_matrix a c d e hac had hae hcd hce hde hp
  obtain ⟨i,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := mult P)
    (s := Finset.univ) hp.ne'
  refine ⟨t,U,w,A,B,hs,hg,hf,hh,hd,hu,he,
    rr_away (S := planeDivisor b a c d e) (U := U) (w := w) (A := A) (B := B)
      (f := markValue b c - markValue b a)
      (g := markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a))
      (h := markValue b e - markValue b a)
      r t a.2 c.2 d.2 e.2 hf hg hs hh hu he ?_⟩
  rw [add_sub_cancel_right]
  exact (h.expansion i).cubic_ne r a c d e hw

#print axioms BranchList.pencil_away
end
end Buchi.S2
