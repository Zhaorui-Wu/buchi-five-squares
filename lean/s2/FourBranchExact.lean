import FourLocalNonzero

open PowerSeries
namespace Buchi.S2.FourBranch
open FourContacts
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] (P : ι → FourBranch K)

/-- Only the degree upper bound on a nonzero quadratic section is
    needed; the selected finite set need not be known to contain all
    zeros of that section. -/
def MinorBound : Prop :=
  ∀ a b c d : Mark, (∀ i, (P i).minor a b c d ≠ 0) →
    ∑ i, (((P i).minor a b c d).order.toNat : ℤ) ≤ 2*degree P

theorem total_score (hm : Degree P (degree P)) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) :
    ∑ i, ((P i).score a b c d : ℤ) = 2*degree P := by
  have he := neighbors
    (four_pairs P _ hm a.1 b.1 c.1 d.1 hab hac had hbc hbd hcd) a.2 b.2 c.2 d.2
  unfold flips four at he
  simp only [score,opp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← he]
  simp only [← add_assoc, Prod.mk.eta]

theorem exact_order (hm : Degree P (degree P)) (hq : MinorBound P) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (i : ι) : ((P i).minor a b c d).order = ((P i).score a b c d : ℕ∞) := by
  have hn (j : ι) := (P j).minor_ne a b c d hab hac had hbc hbd hcd
  have hcast (j : ι) :
      (((P j).minor a b c d).order.toNat : ℕ∞) = ((P j).minor a b c d).order :=
    ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr (hn j))
  have hle (j : ι) :
      ((P j).score a b c d : ℤ) ≤ ((P j).minor a b c d).order.toNat := by
    have h := (P j).minor_bound a b c d hab hac had hbc hbd hcd
    unfold Van at h
    rw [← hcast j] at h
    exact_mod_cast h
  have he : ((P i).score a b c d : ℤ) = ((P i).minor a b c d).order.toNat := by
    by_contra h
    have ht := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hle i) h⟩
    rw [total_score P hm _ _ _ _ hab hac had hbc hbd hcd] at ht
    exact ht.not_ge (hq _ _ _ _ hn)
  rw [← hcast i]
  exact_mod_cast he.symm

#print axioms exact_order
end
end Buchi.S2.FourBranch
