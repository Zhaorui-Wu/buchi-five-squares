import BranchSections
import BranchDist
import BranchPrincipal
import BranchRegular
import BranchDivisor

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]

def BranchAt (b : Fin 5 → D) (p : valuationSubringInProof AA D) (P : FourBranch AA) : Prop :=
  ∃ ι : D →ₐ[AA] LaurentSeries AA, (∀ a ≠ 0, (ι a).order = p.valuationIdentity a) ∧
    P.w ≠ 0 ∧ (P.w.order.toNat : ℤ) = branchDivisor b p ∧
      ∀ i, emb (P.y i) = emb P.w * ι (b i)

theorem FourBranch.distinct (P : FourBranch AA) (a c : Mark) (hac : a.1 ≠ c.1) :
    P.root c - P.root a ≠ 0 := by
  have hn : (c.1.val : PowerSeries AA) - (a.1.val : PowerSeries AA) ≠ 0 :=
    by
      intro he
      have h := congrArg PowerSeries.constantCoeff he
      rw [map_sub,map_natCast,map_natCast,map_zero] at h
      exact hac (Fin.ext (Nat.cast_injective (R := AA) (sub_eq_zero.mp h).symm))
  have h := mul_ne_zero hn (P.defect_ne a)
  rw [← P.product a c.1] at h
  rcases c with ⟨i,_|_⟩
  · exact left_ne_zero_of_mul h
  · exact right_ne_zero_of_mul h

omit [submoduleInProof_4 AA D] in
theorem BranchAt.dist_eq {b : Fin 5 → D} {p : valuationSubringInProof AA D} {P : FourBranch AA}
    (h : BranchAt b p P) (a c : Mark) (hac : a.1 ≠ c.1) :
    (P.dist a c : ℤ) = branchDivisor b p + p.valuationIdentity (markValue b c - markValue b a) := by
  obtain ⟨ι,ho,hw,hm,hy⟩ := h
  have hh (d : Mark) : emb (P.root d) = emb P.w * ι (markValue b d) := by
    unfold FourBranch.root markValue
    split <;> simp only [map_sub,map_neg,map_mul,map_natCast,hy] <;> ring
  have he : emb (P.root c - P.root a) = emb P.w * ι (markValue b c - markValue b a) := by
    rw [map_sub,hh,hh,map_sub,mul_sub]
  obtain ⟨hx,hn⟩ := branch_distance ι P.w _ _ hw (P.distinct a c hac) he
  rw [hm,ho _ hn] at hx
  exact hx

theorem branches_exist (b : Fin 5 → D)
    (hs : ∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2)
    (hn : ¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2)
    (p : valuationSubringInProof AA D) : ∃ P : FourBranch AA, BranchAt b p P := by
  obtain ⟨hm,h,ht⟩ := branch_extremum b p
  obtain ⟨ι,w,y,ho,hw,hm',hy,hf⟩ := branch_regular p b (branchDivisor b p) hm h ht
  obtain ⟨u,v,he,hl⟩ := branchSections b ι w y hw hy hs hn
  exact ⟨⟨w,y,u,v,he,hf,hl⟩,ι,ho,hw,hm',hy⟩

#print axioms BranchAt.dist_eq
#print axioms branches_exist
end
end Buchi.S2
