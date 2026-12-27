import TailTypes

namespace Buchi.S6.Tail

/-- Clear k! in each summand before applying the falling factorial
bounds. The inequality also covers j > l and k-j > r. -/
private theorem chooseTerm (n l r k j a b c : ℕ) (hj : j ≤ k)
    (hl : c*l ≤ a*n) (hr : c*r ≤ b*n) :
    l.choose j * r.choose (k-j) * c^k ≤
      (n+k).choose k * (k.choose j * a^j * b^(k-j)) := by
  have hs : j + (k-j) = k := Nat.add_sub_of_le hj
  have h₁ : l.descFactorial j * c^j ≤ (a*n)^j := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (l.descFactorial_le_pow j)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hl _)
  have h₂ : r.descFactorial (k-j) * c^(k-j) ≤ (b*n)^(k-j) := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (r.descFactorial_le_pow _)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hr _)
  have h₃ : n^k ≤ (n+k).descFactorial k :=
    (Nat.pow_le_pow_left (by omega : n ≤ n+k+1-k) k).trans ((n+k).pow_sub_le_descFactorial k)
  apply (Nat.mul_le_mul_left_iff (Nat.factorial_pos k)).mp
  calc
    _ = k.choose j * ((l.descFactorial j * c^j) * (r.descFactorial (k-j) * c^(k-j))) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
        ← Nat.choose_mul_factorial_mul_factorial hj,show c^k = c^j * c^(k-j) by rw [← pow_add,hs]]
      ac_rfl
    _ ≤ k.choose j * ((a*n)^j * (b*n)^(k-j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = n^k * (k.choose j * a^j * b^(k-j)) := by
      rw [mul_pow,mul_pow,show n^k = n^j * n^(k-j) by rw [← pow_add,hs]]
      ac_rfl
    _ ≤ (n+k).descFactorial k * (k.choose j * a^j * b^(k-j)) :=
      Nat.mul_le_mul_right _ h₃
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]

theorem hyper_bound (n l m : ℕ) (hn : 0 < n) (hl : l ≤ m)
    (h1 : 1000*l ≤ 824*n) (h2 : 10000*(m-l) ≤ 1761*n) :
    hyper m l * 10000^42 ≤ (n+42).choose 42 *
      ∑ j ∈ Finset.range 21, (42).choose j * 8240^j * 1761^(42-j) := by
  rw [hyper,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact chooseTerm n l (m-l) 42 j 8240 1761 10000 (by omega) (by omega) h2

#print axioms hyper_bound
end Buchi.S6.Tail
