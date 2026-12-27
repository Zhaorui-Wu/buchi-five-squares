import Mathlib

open IsLocalRing
namespace Buchi.S9
noncomputable section
variable {K ι J : Type*} [Field K] [Fintype J] {V : ValuationSubring K}
    {A : Option ι × J → V} {U : J → K} {u : V} {x : ι → K} {a : ι → ℕ}

structure PoleRows (A : Option ι × J → V) (U : J → K) (u : V) (x : ι → K) (a : ι → ℕ) : Prop where
  zero : (∑ j, (A (none,j) : K) * U j) = 0
  row : ∀ i, (∑ j, (A (some i,j) : K) * U j) = -(u : K) * x i ^ a i

namespace PoleRows
private theorem incl (V : ValuationSubring K) : Function.Injective V.subtype :=
  fun _ _ h => Subtype.ext h
variable (h : PoleRows A U u x a)
include h

theorem bounded (hμ : u ∈ maximalIdeal V) (hx : ∀ i, x i ∈ V)
    (b : J → V) (hb : ∀ j, (b j : K) = U j) :
    ∀ i, (∑ j, residue V (A (i,j)) * residue V (b j)) = 0 := by
  intro i
  simp only [← map_mul,← map_sum]
  cases i with
  | none =>
    have hz : (∑ j, A (none,j) * b j) = 0 := by
      apply incl V
      simp only [map_sum,map_mul,map_zero]
      have hh := h.zero
      simp only [← hb] at hh
      exact hh
    rw [hz,map_zero]
  | some i =>
    let t : V := ⟨x i,hx i⟩
    have he : (∑ j, A (some i,j) * b j) = -u * t ^ a i := by
      apply incl V
      simp only [map_sum,map_mul,map_pow,map_neg]
      have hh := h.row i
      simp only [← hb] at hh
      exact hh
    rw [he,map_mul,map_neg,(residue_eq_zero_iff _).mpr hμ,neg_zero,zero_mul]

/-- Divide by the pivot of U, never by a row of its generic projection. -/
theorem unbounded (k : ι) (hk : x k ≠ 0) (r : ι → V)
    (hr : ∀ i, (r i : K) = x i ^ a i / x k ^ a k)
    (b : J → V) (d : K) (hb : ∀ j, (b j : K) = U j / d) :
    (∑ j, residue V (A (none,j)) * residue V (b j)) = 0 ∧
    ∀ i, (∑ j, residue V (A (some i,j)) * residue V (b j)) =
      residue V (r i) * ∑ j, residue V (A (some k,j)) * residue V (b j) := by
  have eq (i : Option ι) : V.subtype (∑ j, A (i,j) * b j) =
      (∑ j, (A (i,j) : K) * U j) / d := by
    rw [map_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    change (_ : K) * (b j : K) = _
    rw [hb,mul_div_assoc]
    rfl
  constructor
  · have hz := eq none
    rw [h.zero,zero_div,← map_zero V.subtype] at hz
    rw [← map_zero (residue V),← incl V hz,map_sum]
    simp [map_mul]
  · intro i
    have hh : (∑ j, A (some i,j) * b j) = r i * ∑ j, A (some k,j) * b j := by
      apply incl V
      rw [eq,map_mul,eq,h.row,h.row]
      change _ = (r i : K) * _
      rw [hr, ← mul_div_assoc, mul_comm (-(u : K)) (x k ^ a k), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hk), mul_comm]
    simpa only [map_mul,map_sum] using congrArg (residue V) hh

end PoleRows
end
end Buchi.S9
