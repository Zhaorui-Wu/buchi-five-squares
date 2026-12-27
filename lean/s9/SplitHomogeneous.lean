import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open MvPolynomial
namespace Buchi.S9
noncomputable section
variable {σ ι K : Type*} [Field K] {w : σ → ℕ} {d n : ℕ}
  {g f : MvPolynomial σ K}

/-- Keep only the relevant weight of a multiplier. The case d > n
    needs an explicit zero: natural subtraction alone would retain constants. -/
def trim (w : σ → ℕ) (n d : ℕ) (A : MvPolynomial σ K) :=
  if d ≤ n then weightedHomogeneousComponent w (n-d) A else 0

theorem project_mul (hf : IsWeightedHomogeneous w f d) (A : MvPolynomial σ K) :
    weightedHomogeneousComponent w n (A * f) = trim w n d A * f := by
  classical
  induction A using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul,map_add,ha,hb]
    unfold trim
    split <;> simp [add_mul]
  | monomial m r =>
    have hm := isWeightedHomogeneous_monomial w m r rfl
    have hh := hm.mul hf
    unfold trim
    by_cases h : d ≤ n
    · rw [ite_eq_left h]
      by_cases he : n - d = Finsupp.weight w m
      · rw [he, hm.weightedHomogeneousComponent_same]
        exact weightedHomogeneousComponent_eq_self (by
          rw [show n = Finsupp.weight w m + d by omega]
          exact hm.mul hf)
      · rw [hm.weightedHomogeneousComponent_ne _ he,
          hh.weightedHomogeneousComponent_ne _ (by omega), zero_mul]
    · rw [ite_eq_right h, hh.weightedHomogeneousComponent_ne _ (by omega), zero_mul]

theorem trim_hom (A : MvPolynomial σ K) :
    IsWeightedHomogeneous w (trim w n d A) (n-d) ∧ (trim w n d A ≠ 0 → d ≤ n) := by
  unfold trim
  split
  · exact ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _,fun _ => by assumption⟩
  · exact ⟨isWeightedHomogeneous_zero ..,fun h => False.elim (h rfl)⟩

/-- The fee of each generator is preserved, even when the overall sum
    has cancellations. The hypersurface multiplier is bounded as well. -/
theorem split_homogeneous {U : ι → MvPolynomial σ K} {u : ι → ℕ}
    (hu : ∀ i, IsWeightedHomogeneous w (U i) (u i))
    (hf : IsWeightedHomogeneous w f d) (hg : IsWeightedHomogeneous w g n)
    (hi : g ∈ Ideal.span (Set.range U) ⊔ Ideal.span {f}) :
    ∃ (T : Finset ι) (A : ι → MvPolynomial σ K) (B : MvPolynomial σ K),
      g = (∑ i ∈ T, A i * U i) + B * f ∧
      (∀ i, IsWeightedHomogeneous w (A i) (n-u i) ∧ (A i ≠ 0 → u i ≤ n)) ∧
      IsWeightedHomogeneous w B (n-d) ∧ (B ≠ 0 → d ≤ n) := by
  obtain ⟨L,hL,V,hV,he⟩ := Submodule.mem_sup.mp hi
  obtain ⟨B,rfl⟩ := Ideal.mem_span_singleton.mp hV
  obtain ⟨A,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hL
  refine ⟨A.support,fun i => trim w n (u i) (A i),trim w n d B,?_,
    fun _ => trim_hom _,trim_hom _⟩
  have h := congrArg (weightedHomogeneousComponent w n) he
  rw [map_add, hg.weightedHomogeneousComponent_same, mul_comm f, project_mul hf] at h
  simpa only [Finsupp.sum, smul_eq_mul, map_sum, project_mul (hu _)] using h.symm

#print axioms split_homogeneous
end
end Buchi.S9
