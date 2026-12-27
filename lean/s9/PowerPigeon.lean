import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Ring.GeomSum

namespace Buchi.S9

variable {R : Type*} [CommRing R] {I K : Ideal R} {Q C : R}
    {ρ s b p q M : ℕ} {T : Finset R}

/-- The pigeonhole step, with the empty list allowed when the budget is positive. -/
theorem span_pow_le_of_card (hT : ∀ x ∈ T, x ^ q ∈ K)
    (hcard : T.card ≤ s) (hs : 0 < s) (hq : 0 < q) :
    (Ideal.span (T : Set R)) ^ (s * q) ≤ K := by
  classical
  induction T using Finset.induction_on generalizing s with
  | empty =>
      rw [Finset.coe_empty, Ideal.span_empty]
      exact (Ideal.pow_le_self (Nat.mul_pos hs hq).ne').trans bot_le
  | @insert x T hx ih =>
      have hxK : (Ideal.span {x}) ^ q ≤ K := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
        exact hT x (Finset.mem_insert_self _ _)
      refine (Ideal.pow_le_pow_right (Nat.mul_le_mul_right q hcard)).trans ?_
      rw [Finset.card_insert_of_notMem hx, Nat.succ_mul, Finset.coe_insert, Ideal.span_insert]
      by_cases ht : T = ∅
      · subst T
        simpa using hxK
      rw [Nat.add_comm]
      exact Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le hxK
        (ih (fun y hy => hT y (Finset.mem_insert_of_mem hy))
          le_rfl (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht))))

/-- One more than the floor is sufficient, including when the quotient is exact. -/
theorem choose_power (s : ℕ) (hρ : 0 < ρ) (hq : b + ρ ≤ q) :
    ∃ M : ℕ, b + s * q ≤ ρ * M ∧ ρ * M ≤ (s + 1) * q := by
  refine ⟨(b + s * q) / ρ + 1, (Nat.lt_mul_div_succ _ hρ).le, ?_⟩
  rw [Nat.mul_add, Nat.mul_one, Nat.succ_mul]
  have := Nat.mul_div_le (b + s * q) ρ
  omega

/-- The error modulo C contributes one copy of C, hence q−1 more suffice. -/
theorem pow_mem_of_reduction (hQ : Q ∈ I ^ ρ ⊔ Ideal.span {C})
    (hT : ∀ x ∈ T, x ∈ I) (hcard : T.card ≤ s)
    (hred : ∀ j : ℕ, I ^ (b + j) ≤ (Ideal.span (T : Set R)) ^ j)
    (hs : 0 < s) (hq : 0 < q) (hM : b + s * q ≤ ρ * M)
    (hK : ∀ x ∈ I ⊔ Ideal.span {C}, x ^ q ∈ K) :
    Q ^ M * C ^ (q - 1) ∈ K := by
  obtain ⟨A, hA, D, hD, hsum⟩ := Submodule.mem_sup.mp hQ
  have hpow : A ^ M ∈ I ^ (ρ * M) := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow hA M
  have hAK : A ^ M ∈ K :=
    span_pow_le_of_card (fun x hx => hK x (Ideal.mem_sup_left (hT x hx))) hcard hs hq
      (hred _ (Ideal.pow_le_pow_right hM hpow))
  have hC : C ^ q ∈ K :=
    hK C (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton C)))
  have hd : C ∣ Q - A := by
    rw [← hsum, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mp hD
  obtain ⟨r, hr⟩ := hd.trans (sub_dvd_pow_sub_pow Q A M)
  rw [← sub_add_cancel (Q ^ M) (A ^ M), hr, add_mul, mul_right_comm C r,
    ← pow_succ', Nat.sub_add_cancel hq]
  exact K.add_mem (K.mul_mem_right _ hC) (K.mul_mem_right _ hAK)

theorem exists_pow_mem_span (hQ : Q ∈ I ^ ρ ⊔ Ideal.span {C})
    (hT : ∀ x ∈ T, x ∈ I) (hcard : T.card ≤ s)
    (hred : ∀ j : ℕ, I ^ (b + j) ≤ (Ideal.span (T : Set R)) ^ j)
    (hρ : 0 < ρ) (hs : 0 < s) (hq : b + ρ ≤ q) :
    ∃ M : ℕ, ρ * M ≤ (s + 1) * q ∧ Q ^ M * C ^ (q - 1) ∈
      Ideal.span ((fun x : R => x ^ q) '' (↑(I ⊔ Ideal.span {C}) : Set R)) := by
  obtain ⟨m, hlo, hhi⟩ := choose_power s hρ hq
  exact ⟨m, hhi, pow_mem_of_reduction hQ hT hcard hred hs (by omega) hlo
    (fun x hx => Ideal.subset_span ⟨x, hx, rfl⟩)⟩

theorem exists_pow_mem_map [ExpChar R p] (a : ℕ) (hQ : Q ∈ I ^ ρ ⊔ Ideal.span {C})
    (hT : ∀ x ∈ T, x ∈ I) (hcard : T.card ≤ s)
    (hred : ∀ j : ℕ, I ^ (b + j) ≤ (Ideal.span (T : Set R)) ^ j)
    (hρ : 0 < ρ) (hs : 0 < s) (hq : b + ρ ≤ p ^ a) :
    ∃ M : ℕ, ρ * M ≤ (s + 1) * p ^ a ∧ Q ^ M * C ^ (p ^ a - 1) ∈
      Ideal.map (iterateFrobenius R p a) (I ⊔ Ideal.span {C}) :=
  exists_pow_mem_span hQ hT hcard hred hρ hs hq

#print axioms exists_pow_mem_map

end Buchi.S9
