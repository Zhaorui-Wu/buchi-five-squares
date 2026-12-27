import FourLanding
import FourPlaneSum

open WeierstrassCurve
namespace Buchi.S2.FourBranch
open FourContacts FourKind
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [DecidableEq K]

theorem four_sign_ne_zero (K : Type) [Field K] [CharZero K] [DecidableEq K] (r : FourKind) :
    fourExtend K r r.signPoint ≠ 0 := by
  have hi : Function.Injective (fourExtend K r) :=
    Affine.Point.map_injective (W' := r.curve) (Algebra.ofId ℚ K)
  intro h
  have hn : r.signPoint = 0 := hi (by rw [h,map_zero])
  exact Affine.Point.some_ne_zero _ hn

theorem planePoint_nonzero (P : ι → FourBranch K) (r : FourKind)
    (a b c d : Mark) (hw : FourWindow r a.1 b.1 c.1 d.1)
    (hnz : ∀ n, mult P n ≠ 0 → residue P n d.1 ≠ 0) (n : ι) :
    planePoint P r a b c d n ≠ 0 := by
  by_cases hn : mult P n ≠ 0
  · rw [planePoint_eq P r a b c d n hn]
    obtain ⟨_,_,_,h,_,_⟩ := boundaryPoint_projected P r _ _ _ _ hw n hn (hnz n hn)
    rw [h]
    exact Affine.Point.some_ne_zero _
  have ht := four_sign_ne_zero K r
  simp only [planePoint, ite_eq_right hn, signed, parity]
  split_ifs <;> simp [ht]

variable [Fintype ι]

def LandingCut (P : ι → FourBranch K) : Prop :=
  ∀ (r : FourKind) (i j k l : Fin 5), FourWindow r i j k l →
    (∀ n, mult P n ≠ 0 → residue P n l ≠ 0) → ∀ (s t u v : Bool),
    PlaneCut P (i,s) (j,t) (k,u) (l,v) (planePoint P r (i,s) (j,t) (k,u) (l,v))
      (fourExtend K r r.signPoint)

theorem landing_of_cut {P : ι → FourBranch K}
    (hm : Degree P (degree P)) (hq : MinorBound P)
    (hw : ∀ n, (P n).w ≠ 0) (hf : LandingCut P) : LandingSum P := by
  intro r i j k l hh hnz s t u v
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  refine PlaneCut.planeSum P hm hq hw (i,s) (j,t) (k,u) (l,v)
    ?_ ?_ ?_ ?_ ?_ ?_ (four_sign_ne_zero K r)
    (fun n _ => planePoint_nonzero P r _ _ _ _ hh hnz n) (hf r i j k l hh hnz s t u v)
  all_goals simp only; rcases hh with h|h <;> omega

#print axioms landing_of_cut
end
end Buchi.S2.FourBranch
