import FourBranchDegrees

namespace Buchi.S2.FourBranch
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] (P : ι → FourBranch K)

theorem merge₁ : (allFive P).omit₁ = four P 4 3 2 0 := by
  funext e d c a
  unfold FiveContacts.omit₁ allFive four
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_add]
  apply congrArg Nat.cast
  have he : (P i).five (0,a) (4,e) (3,d) (2,c) (1,false) +
      (P i).five (0,a) (4,e) (3,d) (2,c) (1,true) =
        (P i).quad (0,a) (4,e) (3,d) (2,c) := by
    apply (P i).split_quad (0,a) (4,e) (3,d) (2,c) (1,false) <;> dsimp <;> decide
  have hs : (P i).quad (0,a) (4,e) (3,d) (2,c) = (P i).quad (4,e) (0,a) (3,d) (2,c) := by
    apply (P i).quad12 <;> dsimp <;> decide
  rw [hs] at he
  have h (Q : FourBranch K) (a b c d e : Mark) :
      Q.five a b c d e = Q.five a e d c b := by
    unfold five quad tri
    ac_rfl
  rw [h _ _ (1,false),h _ _ (1,true),he]
  unfold quad tri
  ac_rfl

theorem merge₃ : (allFive P).omit₃ = four P 0 1 2 4 := by
  funext a b c e
  unfold FiveContacts.omit₃ allFive four
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_add]
  apply congrArg Nat.cast
  have h (Q : FourBranch K) (a b c d e : Mark) :
      Q.five a b c d e = Q.five a b c e d := by
    unfold five quad tri
    ac_rfl
  rw [h _ _ _ _ (3,false),h _ _ _ _ (3,true)]
  apply (P i).split_quad (0,a) (1,b) (2,c) (4,e) (3,false) <;> dsimp <;> decide

theorem window_pairs (m : ℤ) (hm : Degree P m)
    {r : FourKind} {a b c d : Fin 5} (hw : FourWindow r a b c d) :
    FourContacts.PairSums (four P a b c d) m := by
  have h₁ : 1 < r.j := by cases r <;> decide
  have h₂ : r.j < r.last := by cases r <;> decide
  apply four_pairs P m hm <;> rcases hw with h|h <;> omega

#print axioms merge₁
#print axioms merge₃
end
end Buchi.S2.FourBranch
