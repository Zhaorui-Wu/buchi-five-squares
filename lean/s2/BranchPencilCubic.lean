import BranchLinear

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch
open scoped Classical
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [Algebra AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
  {P : ↥T → FourBranch AA}

/-- The normalized cubic cannot vanish on the generic image. It suffices to
look in a single completed branch, since there the raw cubic is a nonzero
multiple of the quadratic minor. The sign in the reversed window cancels. -/
theorem BranchAt.cubic_ne {p : valuationSubringInProof AA D} {Q : FourBranch AA}
    (h : BranchAt b p Q) (r : FourKind) (a c d e : Mark)
    (hw : FourWindow r a.1 c.1 d.1 e.1) :
    let x := markValue b c - markValue b a
    let y := markValue b d - markValue b a
    let z := markValue b e - markValue b a
    (y*z^2-z*y^2) + r.j*(z*x^2-x*z^2) + r.last*(x*y^2-y*x^2) ≠ 0 := by
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hm : Q.minor a c d e ≠ 0 := by
    apply Q.minor_ne
    all_goals rcases hw with h|h <;> omega
  obtain ⟨ι,ho,hq,hm',hy⟩ := h
  have hh (j : Mark) : emb (Q.root j) = emb Q.w * ι (markValue b j) := by
    unfold FourBranch.root markValue
    split <;> simp only [map_sub,map_neg,map_mul,map_natCast,hy] <;> ring
  intro x y z hz
  have hc : cubicForm a c d e (Q.delta a c) (Q.delta a d) (Q.delta a e) ≠ 0 := by
    rw [Q.cubic_raw]
    have hn : (-2 : PowerSeries AA) ≠ 0 := by
      intro hh'
      have hu := congrArg PowerSeries.constantCoeff hh'
      rw [map_neg,map_ofNat,map_zero] at hu
      norm_num at hu
    exact mul_ne_zero (mul_ne_zero hn hq) hm
  apply hc
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero]
  have hz' := congrArg ι hz
  dsimp only [x,y,z] at hz'
  simp only [map_add,map_sub,map_mul,map_pow,map_natCast,map_zero] at hz'
  simp only [cubicForm,stepR,delta,map_add,map_sub,map_mul,map_pow,map_natCast,hh]
  rcases hw with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · rw [ha,hb,hc]
    simp only [Nat.cast_add,Nat.cast_one]
    linear_combination emb Q.w ^ 3 * hz'
  have hb' : d.1.val + r.j = c.1.val+1 := hb.symm.trans ha
  have hc' : e.1.val + r.last = c.1.val+1 := hc.symm.trans ha
  have eb := congrArg (fun n : ℕ => (n : LaurentSeries AA)) hb'
  have ec := congrArg (fun n : ℕ => (n : LaurentSeries AA)) hc'
  simp only [Nat.cast_add,Nat.cast_one] at eb ec
  rw [ha,Nat.cast_add,Nat.cast_one,
    show (d.1.val : LaurentSeries AA) = c.1.val+1-r.j from eq_sub_of_add_eq eb,
    show (e.1.val : LaurentSeries AA) = c.1.val+1-r.last from eq_sub_of_add_eq ec]
  linear_combination -(emb Q.w ^ 3) * hz'

#print axioms BranchAt.cubic_ne
end
end Buchi.S2
