import FourLocalOrder

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

theorem total' (a b : Mark) (hn : a.1 ≠ b.1) :
    P.dist a b + P.dist a (b.1,!b.2) = P.budget a := by
  obtain ⟨j,s⟩ := b
  cases s
  · exact P.total a j hn
  · rw [add_comm]
    exact P.total a j hn

theorem residue_eq (a b : Mark) (h : 0 < P.dist a b) :
    (P.root b).constantCoeff = (P.root a).constantCoeff := by
  have hn : (P.root b - P.root a).order ≠ 0 := by
    intro he
    simp [dist,he] at h
  have he := order_ne_zero_iff_constCoeff_eq_zero.mp hn
  rwa [map_sub,sub_eq_zero] at he

theorem double_residue (a b : Mark)
    (h : 0 < P.dist a b) (h' : 0 < P.dist a (b.1,!b.2)) :
    (P.root a).constantCoeff + b.1.val * P.w.constantCoeff = 0 := by
  have h₁ := P.residue_eq a b h
  have h₂ := P.residue_eq a _ h'
  have he : P.root b + P.root (b.1,!b.2) = -2*(b.1.val*P.w) := by
    obtain ⟨j,s⟩ := b
    cases s <;> simp [root] <;> ring
  have h₃ := congrArg PowerSeries.constantCoeff he
  rw [map_add,h₁,h₂,map_mul,map_neg,map_ofNat,map_mul,map_natCast] at h₃
  linear_combination h₃ / 2

/-- At most one of the other indices admits two positive-order
    continuations; otherwise the branch would have a base point. -/
theorem unique_split (a b c : Mark) (hab : a.1 ≠ b.1)
    (hb : 0 < P.dist a b) (hb' : 0 < P.dist a (b.1,!b.2))
    (hc : 0 < P.dist a c) (hc' : 0 < P.dist a (c.1,!c.2)) :
    b.1 = c.1 := by
  have h₁ := P.double_residue a b hb hb'
  have h₂ := P.double_residue a c hc hc'
  by_contra hn
  have hn' : (b.1.val : K) - c.1.val ≠ 0 :=
    sub_ne_zero.mpr (fun he => hn (Fin.ext (Nat.cast_injective (R := K) he)))
  have hw : P.w.constantCoeff = 0 := (mul_eq_zero.mp
    (show ((b.1.val : K) - c.1.val)*P.w.constantCoeff = 0 by
      linear_combination h₁-h₂)).resolve_left hn'
  have hr : (P.root a).constantCoeff = 0 := by simpa [hw] using h₁
  have hd : (P.defect a).constantCoeff = 0 := by
    apply order_ne_zero_iff_constCoeff_eq_zero.mp
    intro hz
    have ht := P.total' a b hab
    simp [budget,hz] at ht
    omega
  obtain ⟨i,hi⟩ := P.free.resolve_left (not_not.mpr hw)
  have he := congrArg PowerSeries.constantCoeff (P.residual a i)
  simp [hr,hw,hd] at he
  exact hi he

def opp (a : Mark) : Mark := (a.1,!a.2)

theorem split (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (hbc : b.1 ≠ c.1) :
    min (P.dist a b) (P.dist a c) + min (P.dist a b) (P.dist a (opp c)) =
      P.dist a b := by
  have hb := P.total' a b hab
  have hc := P.total' a c hac
  have hu := P.unique_split a b c hab
  unfold opp
  by_cases h₁ : 0 < P.dist a b
  · by_cases h₂ : 0 < P.dist a (b.1,!b.2)
    · by_cases h₃ : 0 < P.dist a c
      · have h₄ : ¬ 0 < P.dist a (c.1,!c.2) := fun h₄ => hbc (hu h₁ h₂ h₃ h₄)
        omega
      · omega
    · omega
  · omega

def tri (a b c : Mark) : ℕ := min (P.dist a b) (P.dist a c)
def quad (a b c d : Mark) : ℕ := min (P.tri a b c) (P.dist a d)
def five (a b c d e : Mark) : ℕ := min (P.quad a b c d) (P.dist a e)

theorem split_tri (a b c d : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (had : a.1 ≠ d.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) :
    P.quad a b c d + P.quad a b c (opp d) = P.tri a b c := by
  unfold quad tri
  rcases min_choice (P.dist a b) (P.dist a c) with h|h <;> rw [h]
  · exact P.split a b d hab had hbd
  · exact P.split a c d hac had hcd

theorem split_quad (a b c d e : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1)
    (hbe : b.1 ≠ e.1) (hce : c.1 ≠ e.1) (hde : d.1 ≠ e.1) :
    P.five a b c d e + P.five a b c d (opp e) = P.quad a b c d := by
  unfold five quad
  rcases min_choice (P.tri a b c) (P.dist a d) with h|h <;> rw [h]
  · exact P.split_tri a b c e hab hac hae hbe hce
  · exact P.split a d e had hae hde

#print axioms split_quad
end
end Buchi.S2.FourBranch
