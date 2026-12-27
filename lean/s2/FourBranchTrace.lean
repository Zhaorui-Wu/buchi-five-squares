import FourBranchMerge
import Mathlib.Algebra.Algebra.Hom.Rat

namespace Buchi.S2.FourContacts
variable {G ι : Type} [AddCommGroup G]

def twice (h : FourContacts) : FourContacts := fun a b c d => h a b c d + h a b c d

theorem twice_pairs {h : FourContacts} {m : ℤ} (hp : PairSums h m) :
    PairSums (twice h) (m+m) := by
  intro a b c d
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp a b c d
  unfold twice
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem trace_rule {m : ℤ} {D T : G} (F : G →+ G) (hF : F T = T)
    (hr : Rule m D T) : Rule (m+m) (D + F D) T := by
  obtain ⟨h,hn,hp,he⟩ := hr
  refine ⟨twice h, fun a b c d => add_nonneg (hn ..) (hn ..), twice_pairs hp, ?_⟩
  intro a b c d
  let tr := AddMonoidHom.id G + F
  have ht (n : ℤ) (a b c d : Bool) :
      tr (n • parity T a b c d) = (n+n) • parity T a b c d := by
    have hs : F (parity T a b c d) = parity T a b c d := by
      unfold parity
      split <;> simp [hF]
    simp [tr,map_zsmul,hs,add_zsmul]
  have hh := congrArg tr (he a b c d)
  simp only [map_add,ht,zsmul_neg,map_neg] at hh
  unfold twice
  rw [show m+m-(h a b c d+h a b c d) = m-h a b c d+(m-h a b c d) by ring,zsmul_neg]
  exact hh

/-- Taking the trace of the entire intersection sum makes the
    multiplicities of conjugate branches irrelevant, even if their
    projections coincide. -/
theorem trace_weighted [Fintype ι] (w : ι → ℤ) (F : G →+ G)
    (A B T : G) (hA : F A = B) (hB : F B = A) (hT : F T = T)
    (p : ι → G) (hs : ∀ i, w i ≠ 0 → p i = A ∨ p i = B)
    (hr : Rule (∑ i, w i) (∑ i, w i • p i) T) :
    Rule ((∑ i, w i)+(∑ i, w i)) ((∑ i, w i) • (A+B)) T := by
  have he : ∑ i, w i • p i + F (∑ i, w i • p i) = (∑ i, w i) • (A+B) := by
    rw [map_sum,← Finset.sum_add_distrib,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hw : w i = 0
    · simp [hw]
    rw [map_zsmul, ← smul_add]
    rcases hs i hw with h|h
    · rw [h,hA]
    · rw [h,hB,add_comm B]
  rw [← he]
  exact trace_rule F hT hr

#print axioms trace_weighted
end Buchi.S2.FourContacts
