import SurvivalBudget

open Polynomial
namespace Buchi.S9
noncomputable section

/-- Charge the old raw rows, then a base coefficient in y and one in x.
    Both orders are below P, so the two shifts cost at most 6P together. -/
theorem old_paid (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (f : MvPolynomial (Increments 21) k) (lam : ℕ)
    (τ : PairSlots k 21 →+* (PairSlots k 21)[X])
    (hτ : ∀ g j, (τ g).coeff j =
      (fullShift k p g).coeff (Finsupp.single (true,0) j)) :
    ∀ g ∈ derived (xPairShift k p) (derived τ (rawFamily p f (lam*p^21)) (p^21-1))
      (p^21-1), g ∈ paid p f (3*(lam+2)*p^21) := by
  rintro _ ⟨u,hu,i,hi,rfl⟩
  obtain ⟨v,hv,j,hj,rfl⟩ := hu
  have h0 : v ∈ paid p f (3*(lam*p^21)) := by
    obtain ⟨e,he,rfl⟩ := hv
    exact AddSubgroup.subset_closure
      ⟨e,(wt_le_three_raw p e).trans (Nat.mul_le_mul_left _ he),rfl⟩
  have hb (b : Bool) (n : ℕ) (hn : n ≤ p^21-1) :
      wt p (Finsupp.single (b,(0 : Fin 22)) n) ≤ 3*p^21 :=
    (wt_base p b n).trans_le (Nat.mul_le_mul_left _ (hn.trans (Nat.sub_le _ _)))
  rw [xPair_full,hτ,show 3*(lam+2)*p^21 = 3*(lam*p^21) + 3*p^21 + 3*p^21 by ring]
  exact paid_shift p f (paid_shift p f h0 _ (hb true j hj)) _ (hb false i hi)

#print axioms old_paid
end
end Buchi.S9
