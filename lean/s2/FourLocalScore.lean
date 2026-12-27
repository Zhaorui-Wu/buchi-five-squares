import FourLocalMinor

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

def score (a b c d : Mark) : ℕ :=
  3*P.quad a b c d + P.quad (opp a) b c d + P.quad a (opp b) c d +
  P.quad a b (opp c) d + P.quad a b c (opp d) + P.quad (opp a) (opp b) (opp c) (opp d)

private theorem count (u v w x y z M : ℕ)
    (h₁ : u+x=M) (h₂ : v+y=M) (h₃ : w+z=M)
    (h₄ : 0 < u → 0 < x → 0 < v → 0 < y → False)
    (h₅ : 0 < u → 0 < x → 0 < w → 0 < z → False)
    (h₆ : 0 < v → 0 < y → 0 < w → 0 < z → False) :
    2*min (min u v) w + min (min x v) w + min (min u y) w + min (min u v) z ≤ v+w := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  have h : (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0) := by
    by_cases hx : x=0
    · by_cases hy : y=0
      · exact .inl ⟨hx,hy⟩
      exact .inr (.inl ⟨hx,by
        by_contra hz
        exact h₆ (by omega) (by omega) (by omega) (by omega)⟩)
    exact .inr (.inr ⟨by
      by_contra hy
      exact h₄ (by omega) (by omega) (by omega) (by omega),by
      by_contra hz
      exact h₅ (by omega) (by omega) (by omega) (by omega)⟩)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> omega

theorem term_score (a b c d : Mark) (ha : (P.val a).constantCoeff ≠ 0)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (hf : P.quad (opp a) b c d = 0) :
    Van (P.term a b c d) (P.score a b c d) := by
  have hh := count _ _ _ _ _ _ _ (P.total' a b hab) (P.total' a c hac) (P.total' a d had)
    (fun hb hb' hc hc' => hbc (P.unique_split a b c hab hb hb' hc hc'))
    (fun hb hb' hd hd' => hbd (P.unique_split a b d hab hb hb' hd hd'))
    (fun hc hc' hd hd' => hcd (P.unique_split a c d hac hc hc' hd hd'))
  change 2*P.quad a b c d + P.quad a (opp b) c d + P.quad a b (opp c) d +
    P.quad a b c (opp d) ≤ P.dist a c + P.dist a d at hh
  apply (P.van_term a b c d ha hac had).weaken
  unfold score
  omega

theorem rotate (a b c d : Mark) : P.quad a b c d = P.quad a c d b := by
  unfold quad tri
  ac_rfl

theorem rotate_score (a b c d : Mark) : P.score a b c d = P.score a c d b := by
  unfold score
  rw [P.rotate a b c d,P.rotate (opp a) b c d,P.rotate a (opp b) c d,
    P.rotate a b (opp c) d,P.rotate a b c (opp d),P.rotate (opp a) (opp b) (opp c) (opp d)]
  ac_rfl

theorem van_regular (a b c d : Mark) (ha : (P.val a).constantCoeff ≠ 0)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (hf : P.quad (opp a) b c d = 0) :
    Van (P.minor a b c d) (P.score a b c d) := by
  have hu : (2*P.val a).constantCoeff ≠ 0 := by
    rw [map_mul,map_ofNat]; exact mul_ne_zero (by norm_num) ha
  apply Van.cancel _ hu
  rw [P.cramer]
  refine Van.add (Van.add (P.term_score a b c d ha hab hac had hbc hbd hcd hf) ?_) ?_
  · rw [P.rotate_score]
    rw [P.rotate] at hf
    exact P.term_score a c d b ha hac had hab hcd hbc.symm hbd.symm hf
  · rw [P.rotate_score,P.rotate_score]
    rw [P.rotate,P.rotate] at hf
    exact P.term_score a d b c ha had hab hac hbd.symm hcd.symm hbc hf

#print axioms van_regular
end
end Buchi.S2.FourBranch
