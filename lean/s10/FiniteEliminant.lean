import WeightedBound
open scoped Polynomial
open MvPolynomial
namespace Buchi.S10
variable {ι k : Type} [Field k] [IsAlgClosed k] [Fintype ι]
local notation "R" => MvPolynomial ι k

/-- No bound on the size or dimension of a single fibre is needed. -/
theorem finite_eliminant (I : Ideal R) (x : R)
    (h : ((fun v : ι → k => aeval v x) '' zeroLocus k I).Finite) :
    ∃ g : k[X], g ≠ 0 ∧ Polynomial.aeval x g ∈ I := by
  classical
  let g := ∏ r ∈ h.toFinset, (Polynomial.X - Polynomial.C r)
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => Polynomial.X_sub_C_ne_zero r
  have hv : Polynomial.aeval x g ∈ vanishingIdeal k (zeroLocus k I) := by
    apply mem_vanishingIdeal_iff.mpr
    intro v hv
    unfold g
    rw [map_prod, map_prod]
    apply Finset.prod_eq_zero (i := aeval v x)
    · exact h.mem_toFinset.mpr ⟨v,hv,rfl⟩
    · simp
  rw [vanishingIdeal_zeroLocus_eq_radical] at hv
  obtain ⟨n,hn⟩ := hv
  exact ⟨g^n,pow_ne_zero n hg,by rw [map_pow]; exact hn⟩

#print axioms finite_eliminant
end Buchi.S10
