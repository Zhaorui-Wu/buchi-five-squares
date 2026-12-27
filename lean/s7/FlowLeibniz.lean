import Mathlib

open Finset
open scoped Ring
namespace Buchi.S7
noncomputable section

variable {R A S : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]

/-- The high Leibniz rule, over a ring of arbitrary characteristic. -/
theorem iter_leibniz (D : Derivation R A A) (n : ℕ) (a b : A) :
    D^[n] (a*b) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply',ih,map_sum,map_nsmul,Derivation.leibniz,
      smul_eq_mul,smul_add,sum_add_distrib,add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm,mul_comm]

private theorem inv_fact (n : ℕ) (h : ∀ m ≤ n, IsUnit (m.factorial : S))
    {i j : ℕ} (he : i+j = n) :
    (n.factorial : S)⁻¹ʳ * n.choose i = (i.factorial : S)⁻¹ʳ * (j.factorial : S)⁻¹ʳ := by
  have hc : (n.choose i : S) * i.factorial * j.factorial = (n.factorial : S) := by
    have h' := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
    rw [show n-i = j by omega] at h'
    rw [← Nat.cast_mul,← Nat.cast_mul,h']
  rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _ (h n le_rfl),← hc]
  symm
  calc
    _ = (n.choose i : S) * ((i.factorial : S) * (i.factorial : S)⁻¹ʳ) *
        ((j.factorial : S) * (j.factorial : S)⁻¹ʳ) := by ac_rfl
    _ = _ := by rw [Ring.mul_inverse_cancel _ (h i (by omega)),
      Ring.mul_inverse_cancel _ (h j (by omega)),mul_one,mul_one]

/-- The terms outside the triangle have total exponent at least n + 1. -/
private theorem triangle (n : ℕ) (f g : ℕ → S)
    (hz : ∀ i j, n < i+j → f i * g j = 0) :
    (∑ i ∈ range (n+1), f i) * (∑ j ∈ range (n+1), g j) =
      ∑ l ∈ range (n+1), ∑ ij ∈ antidiagonal l, f ij.1 * g ij.2 := by
  have hd : Set.PairwiseDisjoint (↑(range (n+1))) (fun i : ℕ => antidiagonal i) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy =>
      hij ((mem_antidiagonal.mp hx).symm.trans (mem_antidiagonal.mp hy))
  rw [sum_mul_sum,← sum_product',← sum_biUnion hd]
  symm
  apply sum_subset
  · intro x hx
    obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [mem_range] at hm
    rw [mem_product,mem_range,mem_range]
    omega
  · intro x _ hx
    exact hz _ _ (by
      by_contra! h
      exact hx (mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),mem_antidiagonal.mpr rfl⟩))


variable (D : Derivation R A A) (φ : A →+* S) (n : ℕ) (t : S)

/-- The finite derivative exponential. Only the factorials through n are used. -/
def flow (a : A) : S :=
  ∑ i ∈ range (n+1), (i.factorial : S)⁻¹ʳ * φ (D^[i] a) * t^i

theorem flow_mul (hu : ∀ i ≤ n, IsUnit (i.factorial : S)) (ht : t^(n+1) = 0) (a b : A) :
    flow D φ n t (a*b) = flow D φ n t a * flow D φ n t b := by
  unfold flow
  rw [triangle]
  · refine sum_congr rfl fun m hm => ?_
    have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [iter_leibniz, map_sum,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun ij hij => ?_
    have he : ij.1 + ij.2 = m := HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_nsmul,nsmul_eq_mul,map_mul,← mul_assoc,
      inv_fact m (fun i hi => hu i (hi.trans hm')) he,← he,pow_add]
    ac_rfl
  · intro i j hij
    rw [mul_mul_mul_comm,← pow_add,pow_eq_zero_of_le hij ht,mul_zero]

theorem flow_add (a b : A) :
    flow D φ n t (a+b) = flow D φ n t a + flow D φ n t b := by
  have hh (i : ℕ) : D^[i] (a+b) = D^[i] a + D^[i] b := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply',ih,map_add]
  simp only [flow,hh,map_add,mul_add,add_mul,sum_add_distrib]

theorem flow_fixed {a : A} (ha : D a = 0) :
    flow D φ n t a = φ a := by
  rw [flow,Finset.sum_range_succ']
  have hz (i : ℕ) : D^[i] 0 = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
  simp [Function.iterate_succ_apply,ha,hz]

theorem flow_base {B : Type} [CommRing B] (π : S →+* B) (ht : π t = 0) (a : A) :
    π (flow D φ n t a) = π (φ a) := by
  rw [flow,Finset.sum_range_succ']
  simp [ht]

#print axioms flow_mul
#print axioms flow_fixed
#print axioms flow_base
end
end Buchi.S7
