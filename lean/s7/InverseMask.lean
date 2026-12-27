import InverseNormalize

open MvPolynomial Buchi.S9
namespace Buchi.S7
noncomputable section

/-- Discard all increment slots at level n or higher. -/
def mask (R : Type) [CommRing R] (n : ℕ) : MvPolynomial Slot R →+* MvPolynomial Slot R :=
  eval₂Hom C (fun i => if i.2.val < n then X i else 0)

theorem mask_support {R : Type} [CommRing R] {n : ℕ} {f : MvPolynomial Slot R}
    (h : mask R n f = f) {a : Index} (ha : a ∈ f.support) :
    ∀ j ∈ a.support, j.2.val < n := by
  classical
  intro j hj
  by_contra hn
  apply mem_support_iff.mp ha
  rw [← h, f.as_sum, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [mask, eval₂Hom_monomial, Finsupp.prod]
  by_cases hb : ∀ k ∈ b.support, k.2.val < n
  · have hne : b ≠ a := by rintro rfl; exact hn (hb j hj)
    have he : (∏ k ∈ b.support, (if k.2.val < n then X k else (0 : MvPolynomial Slot R)) ^ b k) =
        ∏ k ∈ b.support, (X k : MvPolynomial Slot R) ^ b k := by
      exact Finset.prod_congr rfl (fun k hk => by rw [ite_eq_left (hb k hk)])
    rw [he, prod_X_pow_eq_monomial, coeff_C_mul, coeff_monomial, ite_eq_right hne, mul_zero]
  · push Not at hb
    obtain ⟨k,hk,hkn⟩ := hb
    rw [Finset.prod_eq_zero hk (by rw [ite_eq_right (not_lt.mpr hkn),
      zero_pow (Finsupp.mem_support_iff.mp hk)]), mul_zero]
    simp

/-- A monomial at the exact raw threshold containing a top slot is
that single slot: no residual factor can have positive raw weight. -/
theorem low_unit {p : ℕ} [Fact p.Prime] {i : Slot} {a : Index}
    (h : raw p a = rawWt p i) (hu : ∃ j ∈ a.support, i.2.val ≤ j.2.val) :
    ∃ b, a = unitSlot (b,i.2) := by
  obtain ⟨j,hj,hij⟩ := hu
  have hp := (Fact.out : p.Prime).one_lt
  have hl : unitSlot j ≤ a :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
  obtain ⟨r,hr⟩ := exists_add_of_le hl
  rw [hr,map_add,show raw p (unitSlot j) = rawWt p j by
    simp [raw,unitSlot,Finsupp.weight_single]] at h
  have hji : j.2.val ≤ i.2.val := (pow_le_pow_iff_right₀ hp).mp
    ((Nat.le_add_right (rawWt p j) (raw p r)).trans_eq h)
  have he : j.2 = i.2 := Fin.ext (le_antisymm hji hij)
  have hz : raw p r = 0 := by
    unfold rawWt at h
    rw [he] at h
    omega
  have hr0 : r = 0 := by
    ext k
    change r k = 0
    by_contra hk
    have hw : rawWt p k ≤ raw p r := Finsupp.le_weight_of_ne_zero' (rawWt p) hk
    exact (not_lt_of_ge (hw.trans_eq hz)) (pow_pos (Fact.out : p.Prime).pos _)
  exact ⟨j.1,by rw [hr,hr0,add_zero,← he]⟩

#print axioms mask_support
#print axioms low_unit
end
end Buchi.S7
