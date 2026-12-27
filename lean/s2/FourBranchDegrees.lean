import FourLocalPairs

namespace Buchi.S2.FourBranch
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] (P : ι → FourBranch K)

/-- The selected finite set contains the zero divisors of all pair
    differences. Each such nonzero linear form has degree m. -/
def Degree (m : ℤ) : Prop :=
  ∀ a b : Mark, a.1 ≠ b.1 → ∑ i, ((P i).dist a b : ℤ) = m

def four (a b c d : Fin 5) : FourContacts :=
  fun s t u v => ∑ i, ((P i).quad (a,s) (b,t) (c,u) (d,v) : ℤ)

def allFive : FiveContacts :=
  fun s t u v w => ∑ i, ((P i).five (0,s) (1,t) (2,u) (3,v) (4,w) : ℤ)

theorem four_nonneg (a b c d : Fin 5) (s t u v : Bool) :
    0 ≤ four P a b c d s t u v := Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)

theorem five_nonneg (s t u v w : Bool) :
    0 ≤ allFive P s t u v w := Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)

theorem four_pairs (m : ℤ) (hm : Degree P m) (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    FourContacts.PairSums (four P a b c d) m := by
  intro s t u v
  unfold four
  simp only [← Finset.sum_add_distrib,← Nat.cast_add]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← hm (a,s) (b,t) hab]
    exact Finset.sum_congr rfl fun i _ => congrArg Nat.cast
      ((P i).pair12 (a,s) (b,t) (c,u) (d,v) hab hac had hbc hbd hcd)
  · rw [← hm (a,s) (c,u) hac]
    exact Finset.sum_congr rfl fun i _ => congrArg Nat.cast
      ((P i).pair13 (a,s) (b,t) (c,u) (d,v) hab hac had hbc hbd hcd)
  · rw [← hm (a,s) (d,v) had]
    exact Finset.sum_congr rfl fun i _ => congrArg Nat.cast
      ((P i).pair14 (a,s) (b,t) (c,u) (d,v) hab hac had hbc hbd hcd)
  · rw [← hm (b,t) (c,u) hbc]
    exact Finset.sum_congr rfl fun i _ => congrArg Nat.cast
      ((P i).pair23 (a,s) (b,t) (c,u) (d,v) hab hac had hbc hbd hcd)
  · rw [← hm (b,t) (d,v) hbd]
    exact Finset.sum_congr rfl fun i _ => congrArg Nat.cast
      ((P i).pair24 (a,s) (b,t) (c,u) (d,v) hab hac had hbc hbd hcd)
  · rw [← hm (c,u) (d,v) hcd]
    exact Finset.sum_congr rfl fun i _ => congrArg Nat.cast
      ((P i).pair34 (a,s) (b,t) (c,u) (d,v) hab hac had hbc hbd hcd)

theorem five_pair13 (m : ℤ) (hm : Degree P m) :
    FiveContacts.Pair13 (allFive P) m := by
  intro b d
  have he := (four_pairs P m hm 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false b false d).2.2.2.2.1
  have hs (a c : Bool) :
      allFive P a b c d false + allFive P a b c d true = four P 0 1 2 3 a b c d := by
    unfold allFive four
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_add]
    apply congrArg Nat.cast
    apply (P i).split_quad (0,a) (1,b) (2,c) (3,d) (4,false) <;> dsimp <;> decide
  rw [← he]
  change _ = four P 0 1 2 3 false b false d + four P 0 1 2 3 false b true d +
    four P 0 1 2 3 true b false d + four P 0 1 2 3 true b true d
  rw [← hs,← hs,← hs,← hs]
  ring

#print axioms five_pair13
end
end Buchi.S2.FourBranch
