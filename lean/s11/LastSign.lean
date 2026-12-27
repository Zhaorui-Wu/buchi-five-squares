import Mathlib

open Polynomial
namespace Buchi.S11

/-- The signed divisor is handled by a finite geometric sum, without
inverting the leading monomial. The construction also covers j = 0. -/
theorem last_sign {S : Type} [CommRing S] (σ : S →+* S[X]) (M Z B X Y : S)
    (d j K P : ℕ) (hM : M = X^d) (hB : B = M+Z) (hj : j*d ≤ K)
    (hx : (σ X).natDegree ≤ P) (hy : (σ Y).natDegree ≤ P)
    (hz : (σ Z).natDegree ≤ d*P) :
    ∃ Q : S, Q*B = (X*Y)^K - X^(K-j*d)*Y^K*(-Z)^j ∧
      (σ Q).natDegree ≤ 3*K*P ∧
      (σ (X^(K-j*d)*Y^K*(-Z)^j)).natDegree ≤ 2*K*P := by
  let g := ∑ i ∈ Finset.range j, M^i * (-Z)^(j-1-i)
  have hg : g*B = M^j - (-Z)^j := by
    rw [hB, ← sub_neg_eq_add]
    exact geom_sum₂_mul M (-Z) j
  have hm : (σ M).natDegree ≤ d*P := by
    rw [hM, map_pow]
    exact natDegree_pow_le_of_le d hx
  have hn : (σ (-Z)).natDegree ≤ d*P := by simpa using hz
  have dg : (σ g).natDegree ≤ j*(d*P) := by
    rw [show g = _ from rfl, map_sum]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [map_mul, map_pow, map_pow]
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hm)
      (natDegree_pow_le_of_le _ hn)).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by have := Finset.mem_range.mp hi; omega)
  have db (a : S) (ha : (σ a).natDegree ≤ j*(d*P)) :
      (σ (X^(K-j*d)*Y^K*a)).natDegree ≤ 2*K*P := by
    rw [map_mul, map_mul, map_pow, map_pow]
    refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le
      (natDegree_pow_le_of_le _ hx) (natDegree_pow_le_of_le _ hy)) ha).trans ?_
    rw [← mul_assoc j, ← add_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨X^(K-j*d)*Y^K*g, ?_, (db g dg).trans ?_, db _ ?_⟩
  · rw [mul_assoc _ g B, hg, mul_sub, hM, ← pow_mul, Nat.mul_comm d j,
      mul_right_comm, ← pow_add, Nat.sub_add_cancel hj, mul_pow]
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · rw [map_pow]
    exact natDegree_pow_le_of_le _ hn

#print axioms last_sign
end Buchi.S11
