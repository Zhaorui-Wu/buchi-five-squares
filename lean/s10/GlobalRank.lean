import Small
import Mathlib

open MvPolynomial
namespace Buchi.S10

variable {ι k : Type} [Field k] [Fintype ι]

/-- The global weighted degree bound gives exactly the monomial basis
indexed by the closed integral simplex. -/
theorem global_rank (b : ι → ℕ) (hb : ∀ i, 0 < b i) (d : ℕ) :
    let V := restrictSupport k {u : ι →₀ ℕ | Finsupp.weight b u ≤ d}
    Module.Finite k V ∧ Module.finrank k V = Nat.card (small b d) := by
  let s : Set (ι →₀ ℕ) := {u | Finsupp.weight b u ≤ d}
  let _ : Finite s := small_finite b hb d
  let B := basisRestrictSupport k s
  exact ⟨Module.Finite.of_basis B, Module.finrank_eq_nat_card_basis B⟩

/-- Prescribe every low coefficient in the local polynomial coordinates
by writing the corresponding finite sum and undoing the coordinate change. -/
theorem local_coeff_map (c : ι → ℕ) (hc : ∀ i, 0 < c i) (d : ℕ)
    (e : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k) :
    ∃ L : MvPolynomial ι k →ₗ[k] (small c d → k), Function.Surjective L ∧
      ∀ x, (∀ u ∈ (e x).support, d < Finsupp.weight c u) → L x = 0 := by
  classical
  let _ : Finite (small c d) := small_finite c hc d
  let _ := Fintype.ofFinite (small c d)
  let L : MvPolynomial ι k →ₗ[k] (small c d → k) :=
    LinearMap.pi fun u => (lcoeff k u.val).comp e.toLinearMap
  refine ⟨L, ?_, ?_⟩
  · intro z
    refine ⟨e.symm (∑ u : small c d, monomial u.val (z u)), ?_⟩
    funext v
    change (e (e.symm _)).coeff v.val = z v
    rw [AlgEquiv.apply_symm_apply, coeff_sum, Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro u _ huv
      rw [coeff_monomial, ite_eq_right (fun h => huv (Subtype.ext h))]
  · intro x hx
    funext u
    change (e x).coeff u.val = 0
    exact notMem_support_iff.mp (fun h => (hx u.val h).not_ge u.property)

#print axioms global_rank
#print axioms local_coeff_map
end Buchi.S10
