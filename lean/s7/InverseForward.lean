import InverseNormalize
import InverseProducts

open MvPolynomial Buchi.S9
namespace Buchi.S7
noncomputable section

variable {S R : Type} [CommRing S] [CommRing R] {p : ℕ} {σ : S →+* Polynomial S}
    {pi0 : S} {φ : Slot → MvPolynomial Slot S}

/-- Diagonal of the substituted monomial with exponent vector a. -/
def diagonal (φ : Slot → MvPolynomial Slot S) (a : Index) : S :=
  ∏ i, ((φ i).coeff (unitSlot i)) ^ a i

theorem Forward.complement_diagonal (h : Forward p σ pi0 φ) (a : Index) :
    ∃ u : S, u * diagonal φ a = pi0 ^ raw p a ∧ (σ u).natDegree ≤ 10 * raw p a := by
  choose v hv dv using h.complement
  refine ⟨∏ i, v i ^ a i, ?_, ?_⟩
  · rw [diagonal, ← Finset.prod_mul_distrib]
    simp only [← mul_pow, hv, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      raw, Finsupp.weight_eq_sum, smul_eq_mul, mul_comm (a _)]
  · rw [map_prod, raw, Finsupp.weight_eq_sum, Finset.mul_sum]
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [map_pow, smul_eq_mul, mul_left_comm 10]
    exact Polynomial.natDegree_pow_le_of_le _ (dv i)

variable (τ : R →+* S)

/-- The scaled substitution is a finite sum of normalized monomials.
The base change τ may map the actual nested pair ring into a larger
label ring; it need not be injective. -/
private theorem stretch_eval (g : MvPolynomial Slot R) (ψ : Slot → MvPolynomial Slot S)
    (hs : ∀ i, stretch p pi0 (φ i) =
      C (pi0 ^ aux p i * (φ i).coeff (unitSlot i)) * ψ i) (b : Index) :
    pi0 ^ q p b * (eval₂Hom (C.comp τ) φ g).coeff b =
      ∑ a ∈ g.support, (∏ i, (ψ i) ^ a i).coeff b *
        (pi0 ^ q p a * diagonal φ a * τ (g.coeff a)) := by
  rw [← stretch_coeff]
  conv_lhs => rw [g.as_sum, map_sum, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc (x : S) : stretch p pi0 (C x) = C x := by simp [stretch]
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), RingHom.comp_apply,
    map_mul, hc, map_prod]
  simp only [map_pow, hs]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, coeff_C_mul,
    q, Finsupp.weight_eq_sum, smul_eq_mul, mul_comm (a _), diagonal]
  ac_rfl

/-- Absent diagonal entries may be inserted without changing the sum,
since the corresponding original coefficient is then zero. -/
private theorem diagonal_row (g : MvPolynomial Slot R)
    (ψ : Slot → MvPolynomial Slot S) (hψ : ∀ i, Normal p σ (unitSlot i) (ψ i))
    (hs : ∀ i, stretch p pi0 (φ i) =
      C (pi0 ^ aux p i * (φ i).coeff (unitSlot i)) * ψ i) (b : Index) :
    pi0 ^ q p b * diagonal φ b * τ (g.coeff b) +
      ∑ a ∈ (g.support.erase b) with b ∈ (∏ i, (ψ i) ^ a i).support,
        (∏ i, (ψ i) ^ a i).coeff b * (pi0 ^ q p a * diagonal φ a * τ (g.coeff a)) =
    pi0 ^ q p b * (eval₂Hom (C.comp τ) φ g).coeff b := by
  classical
  rw [stretch_eval τ g ψ hs, Finset.sum_filter]
  let F (a : Index) := (∏ i, (ψ i) ^ a i).coeff b * (pi0 ^ q p a * diagonal φ a * τ (g.coeff a))
  have hf (a : Index) : (if b ∈ (∏ i, (ψ i) ^ a i).support then F a else 0) = F a := by
    split
    · rfl
    · rename_i ha
      simp [F, notMem_support_iff.mp ha]
  change _ + (∑ a ∈ g.support.erase b, if b ∈ (∏ i, (ψ i) ^ a i).support then F a else 0)
    = ∑ a ∈ g.support, F a
  simp only [hf]
  by_cases hb : b ∈ g.support
  · have hdiag : F b = pi0 ^ q p b * diagonal φ b * τ (g.coeff b) := by
      unfold F
      rw [(normal_product hψ b).diag, one_mul]
    rw [← hdiag]
    exact Finset.add_sum_erase _ F hb
  · simp [notMem_support_iff.mp hb]

variable [Fact p.Prime]

/-- Construct the entire triangular system using only forward slot
hypotheses. No inverse, tree expansion or formal series is assumed. -/
def Forward.inverseData (h : Forward p σ pi0 φ) (hp : (σ pi0).natDegree ≤ 10)
    (τ : R →+* S) (g : MvPolynomial Slot R) :
    InverseData p σ pi0 (fun i => τ (g.coeff i))
      (fun i => (eval₂Hom (C.comp τ) φ g).coeff i) := by
  classical
  choose ψ hψ hs using normalize_slot h hp
  refine {
    diag := diagonal φ
    low := fun b => (g.support.erase b).filter (fun a => b ∈ (∏ i, (ψ i) ^ a i).support)
    coeff := fun b a => (∏ i, (ψ i) ^ a i).coeff b
    complement := h.complement_diagonal
    off := ?_
    row := diagonal_row τ g ψ hψ hs }
  intro b a ha
  obtain ⟨hab, hb⟩ := Finset.mem_filter.mp ha
  exact (normal_product hψ a).off b hb (Ne.symm (Finset.mem_erase.mp hab).1)

#print axioms Forward.inverseData
end
end Buchi.S7
