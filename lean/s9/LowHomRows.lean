import LowHom
namespace Buchi.S9.Iterated
open MvPolynomial
noncomputable section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime]

/-- Each nonzero summand uses only an integer and a power of the
    homogenizing coordinate as multiplier. The degree hypothesis is
    needed only at the matching raw weight. -/
theorem low_homogeneous
    (f : MvPolynomial (Increments 21) k)
    (U : (Increments 21 →₀ ℕ) → BoxSlots k 21)
    (u : (Increments 21 →₀ ℕ) → ℕ)
    (I : Ideal (BoxSlots k 21))
    (G : BoxSlots k 21) (n z : ℕ)
    {a : Increments 21 →₀ ℕ} {b : Fin 21 →₀ ℕ}
    (ha : wt p a ≤ z * p^21)
    (hb : Finsupp.weight (rawSide p) b ≤ reserve9 * p^21)
    (hg : IsWeightedHomogeneous (hWeight p) G n)
    (hflat : flattenPair k 21 G = (twice k 21 p f).coeff (jointIndex a b))
    (hU : ∀ i ∈ (pairShift k 21 p f).support,
      wt p i ≤ (z + reserve9) * p^21 →
      Finsupp.weight (rawWt p) i = Finsupp.weight (fun j : Both 21 => rawWt p j.2) (jointIndex a b) →
      U i ∈ I ∧ IsWeightedHomogeneous (hWeight p) (U i) (u i) ∧ u i ≤ n ∧
      flattenPair k 21 (U i) = (pairShift k 21 p f).coeff i) :
    G ∈ I := by
  classical
  let e := jointIndex a b
  let S := (pairShift k 21 p f).support.filter (fun i : Increments 21 →₀ ℕ =>
    wt p i ≤ (z + reserve9) * p^21 ∧ Finsupp.weight (rawWt p) i =
      Finsupp.weight (fun j : Both 21 => rawWt p j.2) e)
  let Q := ∑ i ∈ S, mult p i e • pad n (u i) (U i)
  have hS (i) (hi : i ∈ S) :=
    hU i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  have hq : IsWeightedHomogeneous (hWeight p) Q n := by
    apply (weightedHomogeneousSubmodule k (hWeight p) n).sum_mem
    intro i hi
    apply zsmul_mem
    exact pad_grade (hS i hi).2.1 (hS i hi).2.2.1
  have he : flattenPair k 21 G = flattenPair k 21 Q := by
    unfold Q
    rw [hflat,first_exact p f ha hb,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_zsmul,pad_flatten,(hS i hi).2.2.2,zsmul_eq_mul,mul_comm]
  rw [flatten_injective hg hq he]
  apply I.sum_mem
  intro i hi
  apply zsmul_mem
  exact I.mul_mem_right _ (hS i hi).1

#print axioms low_homogeneous
end
end Buchi.S9.Iterated
