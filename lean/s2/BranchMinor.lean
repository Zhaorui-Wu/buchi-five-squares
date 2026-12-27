import BranchGeometryList
import FourBranchPlane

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

/-- The quadratic determinant on the generic affine chart. -/
def branchMinor (b : Fin 5 → D) (a c d e : Mark) : D :=
  let r (j : Mark) := (j.1.val:D) - a.1.val
  let δ (j : Mark) := markValue b j - markValue b a
  r c*(r e-r d)*δ d*δ e + r d*(r c-r e)*δ e*δ c + r e*(r d-r c)*δ c*δ d

theorem BranchAt.minor_eq {p : valuationSubringInProof AA D} {Q : FourBranch AA}
    (h : BranchAt b p Q) (a c d e : Mark) :
    (Q.minor a c d e ≠ 0 ↔ branchMinor b a c d e ≠ 0) ∧
    (branchMinor b a c d e ≠ 0 →
      ((Q.minor a c d e).order.toNat : ℤ) =
        2 * branchDivisor b p + p.valuationIdentity (branchMinor b a c d e)) := by
  obtain ⟨ι,ho,hw,hm,hy⟩ := h
  have hh (j : Mark) : emb (Q.root j) = emb Q.w * ι (markValue b j) := by
    unfold FourBranch.root markValue
    split <;> simp only [map_sub,map_neg,map_mul,map_natCast,hy] <;> ring
  have he : emb (Q.minor a c d e) = emb (Q.w ^ 2) * ι (branchMinor b a c d e) := by
    simp only [FourBranch.minor,delta,stepR,branchMinor,map_add,map_mul,map_sub,map_natCast,map_pow,hh]
    ring
  have hz : Q.minor a c d e ≠ 0 ↔ branchMinor b a c d e ≠ 0 := by
    rw [← map_ne_zero_iff (emb) HahnSeries.ofPowerSeries_injective,he,mul_ne_zero_iff,
      map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective,map_ne_zero]
    exact and_iff_right (pow_ne_zero 2 hw)
  refine ⟨hz,fun hn => ?_⟩
  have hx := (branch_distance ι _ _ _ (pow_ne_zero 2 hw) (hz.mpr hn) he).1
  have hnt := PowerSeries.order_eq_top.not.mpr hw
  rw [pow_two,PowerSeries.order_mul,ENat.toNat_add hnt hnt,Nat.cast_add,hm,ho _ hn] at hx
  omega

variable [submoduleInProof_4 AA D]

theorem BranchList.minorBound (h : BranchList b T P)
    (hs : ∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2)
    (hn : ¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2) :
    MinorBound P := by
  classical
  intro a c d e hz
  rcases isEmpty_or_nonempty ↥T with he|hq
  · simp [degree]
  let q : ↥T := Classical.choice hq
  let F := branchMinor b a c d e
  have hv : F ≠ 0 := ((h.expansion q).minor_eq a c d e).1.mp (hz q)
  let A := natDegreeBound AA F
  have hpos (p : valuationSubringInProof AA D) (hp : p ∉ T) : 0 ≤ A p := by
    obtain ⟨Q,hQ⟩ := branches_exist b hs hn p
    have h0 : branchDivisor b p = 0 := Finsupp.notMem_support_iff.mp (fun hm => hp (h.poles hm))
    have h1 := (hQ.minor_eq a c d e).2 hv
    rw [h0,mul_zero,zero_add] at h1
    unfold A F
    rw [valuationIdentityIdentity_3,← h1]
    omega
  have htotal : ∑ p : ↥T, A p.val ≤ 0 := by
    rw [Finset.sum_coe_sort]
    have hs' : A.support ⊆ T ∪ A.support := Finset.subset_union_right
    have hsum := branch_degree_support A hs'
    rw [Finset.sum_coe_sort] at hsum
    have hzero : A.degree = 0 := by unfold A; rw [pderivLeTotalDegree]
    rw [← hzero,← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun p _ hp => hpos p hp)
  have he (p : ↥T) : (((P p).minor a c d e).order.toNat : ℤ) =
      2 * mult P p + A p.val := by
    obtain ⟨_,_,_,hm,_⟩ := h.expansion p
    unfold mult A F
    rw [hm,valuationIdentityIdentity_3]
    exact ((h.expansion p).minor_eq a c d e).2 hv
  simp only [he, Finset.sum_add_distrib,← Finset.mul_sum,degree]
  omega

theorem BranchList.planePush (h : BranchList b T P)
    (hs : ∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2)
    (hn : ¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2)
    (hπ : PlaneSections P (RingHom.id AA)) :
    PlanePush P (RingHom.id AA) :=
  plane_push P (RingHom.id AA) h.totals.2 (h.minorBound hs hn)
    (fun p => by obtain ⟨_,_,hw,_⟩ := h.expansion p; exact hw) hπ

#print axioms BranchList.minorBound
#print axioms BranchList.planePush
end
end Buchi.S2
