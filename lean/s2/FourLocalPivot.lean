import FourLocalSplit

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

theorem ord_dist (a b : Mark) (hab : a.1 ≠ b.1) :
    (P.dist a b : ℕ∞) = (P.root b-P.root a).order := by
  apply ENat.natCast_toNat_eq_self.mpr
  obtain ⟨j,s⟩ := b
  have h := congrArg PowerSeries.order (P.product a j)
  rw [order_mul,order_mul,index_order (K := K) hab,zero_add] at h
  have hn := order_eq_top.not.mpr (P.defect_ne a)
  cases s
  · intro hz
    exact hn (by rw [← h,hz,top_add])
  · intro hz
    exact hn (by rw [← h,hz,add_top])

theorem symm (a b : Mark) : P.dist a b = P.dist b a := by
  unfold dist
  rw [← neg_sub (P.root a) (P.root b),order_neg]

theorem triangle (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (hbc : b.1 ≠ c.1) : min (P.dist a b) (P.dist a c) ≤ P.dist b c := by
  have he := min_order_le_order_add (P.root a-P.root b) (P.root c-P.root a)
  rw [add_comm,sub_add_sub_cancel,← P.ord_dist b c hbc,← P.ord_dist b a hab.symm,
    ← P.ord_dist a c hac, P.symm b a] at he
  rw [min_le_iff] at he ⊢
  exact_mod_cast he

theorem tri12 (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (hbc : b.1 ≠ c.1) : P.tri a b c = P.tri b a c := by
  unfold tri
  exact le_antisymm
    (le_min (by rw [P.symm b a]; exact min_le_left _ _) (P.triangle a b c hab hac hbc))
    (le_min (by rw [P.symm b a]; exact min_le_left _ _) (P.triangle b a c hab.symm hbc hac))

theorem quad12 (a b c d : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) :
    P.quad a b c d = P.quad b a c d := by
  have h₁ := P.tri12 a b c hab hac hbc
  have h₂ := P.tri12 a b d hab had hbd
  unfold quad tri at *
  omega

theorem quad23 (a b c d : Mark) : P.quad a b c d = P.quad a c b d := by
  unfold quad tri
  rw [min_comm (P.dist a b)]

theorem quad34 (a b c d : Mark) : P.quad a b c d = P.quad a b d c := by
  unfold quad tri
  omega

theorem five12 (a b c d e : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (hbe : b.1 ≠ e.1) : P.five a b c d e = P.five b a c d e := by
  have h₁ := P.quad12 a b c d hab hac had hbc hbd
  have h₂ := P.tri12 a b e hab hae hbe
  unfold five quad tri at *
  omega

#print axioms five12
end
end Buchi.S2.FourBranch
