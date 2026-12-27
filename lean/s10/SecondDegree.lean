import JetTrunc
import LocalShift
import ContactNumbers

open MvPolynomial Buchi.S9
namespace Buchi.S10
noncomputable section
variable {k L : Type} [Field k] [Field L]

def secondEnergy (p : ℕ) (i : Increments 21) : ℕ :=
  if i.1 then i.2.val*p^i.2.val else 0

def secondDegree (p : ℕ) (i : Increments 21) : ℕ :=
  if i.1 then bWt p i.2 else 0

theorem second_degree (p : ℕ) (u : Increments 21 →₀ ℕ)
    (hr : Finsupp.weight (rawWt p) u ≤ 2*A*p^21)
    (he : 1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A*p^21) :
    Finsupp.weight (secondDegree p) u ≤ d*p^21 := by
  have hb : Finsupp.weight (secondDegree p) u ≤
      Finsupp.weight (rawWt p) u + 30 * Finsupp.weight (secondEnergy p) u := by
    simp only [Finsupp.weight_eq_sum,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold rawWt secondDegree secondEnergy bWt
    split
    · exact le_of_eq (by ring)
    · simp
  have hn := Nat.mul_le_mul_right (p^21) check.2.2.1
  unfold num den at hn
  rw [Nat.mul_comm d] at hn
  simp only [Nat.mul_assoc] at hr he hn
  omega

theorem weighted_subst {ι σ : Type} (w : ι → ℕ) (b : σ → ℕ)
    (ψ : MvPolynomial ι k →+* MvPolynomial σ L)
    (hg : ∀ t, ψ (C t) ∈ globalB L b 0) (hx : ∀ i, ψ (X i) ∈ globalB L b (w i))
    (f : MvPolynomial ι k) (n : ℕ)
    (hf : ∀ u ∈ f.support, Finsupp.weight w u ≤ n) : ψ f ∈ globalB L b n := by
  have hm (a : k) (u : ι →₀ ℕ) : ψ (monomial u a) ∈ globalB L b (Finsupp.weight w u) := by
    induction u using Finsupp.induction with
    | zero => rw [← C_apply,map_zero]; exact hg _
    | single_add i m u _ _ ih =>
      rw [monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single, smul_eq_mul]
      exact global_mul b _ _ _ _ (global_pow b _ (hx i) m) ih
  rw [f.as_sum,map_sum]
  apply Submodule.sum_mem
  intro i hi
  exact (global_mem_iff ..).mpr fun j hj => ((global_mem_iff ..).mp (hm _ _) j hj).trans (hf i hi)

#print axioms second_degree
#print axioms weighted_subst
end
end Buchi.S10
