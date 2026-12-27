import SecondLowRows
import GroundCurve
import GenericToJets

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k E J : Type} [Field k] [Field E] [Algebra k E] {p : ℕ} [Fact p.Prime]
    [IsAlgClosed k] [CharP k p] [PerfectRing k p] [CharP E p]
    {x v : E} {G : (Slots k 21)[X]} {jets : SecondJetInput p x v G J}
    {c : k[X][X]} {s o : Set (PairSlots k 21)}
local notation "R₉" => BuchiS8.R
local notation "P₉" => p ^ 21

def postFamily (p : ℕ) [Fact p.Prime] (s o : Set (PairSlots k 21)) :=
  derived (xPairShift k p) (secondFamily p s ∪ o) (p^21 - 1)

def OrdinaryRelation (p : ℕ) (c : k[X][X]) (T : Set (PairSlots k 21)) (d : ℕ) : Prop :=
  ∃ A : k[X][X], ¬ c ∣ A ∧ (∀ i ∈ A.support, (A.coeff i).natDegree + i ≤ d) ∧
    planeLift k p (curveStar (p^21) A) ∈ bounded (pairScale k 21 p) T (d * p^21)

theorem SecondPresentation.restore [Fintype J] (a : SecondPresentation p c jets)
    (hc : Prime c) (dc : 0 < c.natDegree) (hF : Prime (curveStar P₉ c))
    (hG : RowMod (pairScale k 21 p) s (R₉^23 * P₉)
      (planeLift k p (curveStar P₉ c)) (slotLift k p G))
    (B : k[X][X]) (hb : B ≠ 0) (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉)
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉)) :
    OrdinaryRelation p c (postFamily p s o) (R₉^27) := by
  have hr : 2 ≤ R₉ := by unfold BuchiS8.R; decide +kernel
  obtain ⟨n,hw,hn⟩ := a.contract
  obtain ⟨Q,L,W,hq,he,hl,dq,dw⟩ := second_relation hr (Fact.out : p.Prime).pos
    _ hF a.H a.d a.U a.u a.hH a.hd a.hF (a.low_rows hG) hw hn
  exact restore_final p hr c B hc dc hF hb db
    (bounded_weaken (Set.subset_union_right (s := secondFamily p s)) le_rfl hB)
    Q L W hq he (bounded_weaken Set.subset_union_left le_rfl hl) dq dw

#print axioms SecondPresentation.restore
end
end Buchi.S9
