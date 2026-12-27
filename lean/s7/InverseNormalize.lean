import Inverse

open MvPolynomial Buchi.S9
namespace Buchi.S7
noncomputable section

variable {S : Type} [CommRing S] {p : ℕ} {σ : S →+* Polynomial S}
    {pi0 : S} {φ : Slot → MvPolynomial Slot S}

def unitSlot (i : Slot) : Index := Finsupp.single i 1

/-- Forward slot conditions, expressed entirely before inversion. The
complement is bounded separately, so S need not be an integral domain. -/
structure Forward (p : ℕ) (σ : S →+* Polynomial S) (pi0 : S)
    (φ : Slot → MvPolynomial Slot S) : Prop where
  complement : ∀ i, ∃ u : S, u * (φ i).coeff (unitSlot i) = pi0 ^ rawWt p i ∧
    (σ u).natDegree ≤ 10 * rawWt p i
  off : ∀ i, ∀ j ∈ (φ i).support, j ≠ unitSlot i →
    charge p (unitSlot i) ≤ charge p j ∧ aux p i + rawWt p i ≤ q p j ∧
      (σ ((φ i).coeff j)).natDegree ≤ 1000 * rawWt p i

/-- Dilation on increment variables, keeping the coefficient ring fixed. -/
def stretch (p : ℕ) (pi0 : S) : MvPolynomial Slot S →+* MvPolynomial Slot S :=
  eval₂Hom C (fun i => C (pi0 ^ aux p i) * X i)

theorem stretch_coeff (p : ℕ) (pi0 : S) (g : MvPolynomial Slot S) (e : Index) :
    (stretch p pi0 g).coeff e = pi0 ^ q p e * g.coeff e := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, mul_add]
  | monomial d a =>
    simp only [stretch, eval₂Hom_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      ← map_pow, ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      prod_X_pow_eq_monomial, coeff_C_mul, coeff_monomial]
    by_cases h : d = e
    · subst d
      simp [q, Finsupp.weight_apply, Finsupp.sum, mul_comm]
    · simp [h]

theorem q_unit (p : ℕ) (i : Slot) : q p (unitSlot i) = aux p i := by
  simp [q, unitSlot, Finsupp.weight_single]

/-- Coefficientwise normalization. The excess auxiliary order pays the
complementary diagonal factor even when the original diagonal vanishes. -/
theorem normalize_slot [Fact p.Prime] (h : Forward p σ pi0 φ)
    (hp : (σ pi0).natDegree ≤ 10) (i : Slot) :
    ∃ ψ : MvPolynomial Slot S, Normal p σ (unitSlot i) ψ ∧
      stretch p pi0 (φ i) = C (pi0 ^ aux p i * (φ i).coeff (unitSlot i)) * ψ := by
  classical
  obtain ⟨u,hu,du⟩ := h.complement i
  let v (j : Index) := pi0 ^ (q p j - (aux p i + rawWt p i)) * u * (φ i).coeff j
  let ψ := monomial (unitSlot i) (1:S) +
    ∑ j ∈ (φ i).support.erase (unitSlot i), monomial j (v j)
  have coeff (j : Index) : ψ.coeff j =
      if j = unitSlot i then 1 else v j := by
    simp only [ψ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_erase]
    by_cases he : j = unitSlot i
    · subst j
      simp
    · by_cases hj : j ∈ (φ i).support
      · simp [he, Ne.symm he, hj]
      · simp [he, Ne.symm he, hj, v, notMem_support_iff.mp hj]
  refine ⟨ψ, ⟨by simp [coeff], ?_⟩, ?_⟩
  · intro j hj he
    have hmem : j ∈ (φ i).support := by
      by_contra hn
      apply mem_support_iff.mp hj
      simp [coeff, he, v, notMem_support_iff.mp hn]
    obtain ⟨hc,hg,hd⟩ := h.off i j hmem he
    have hr : 0 < rawWt p i := pow_pos (Fact.out : p.Prime).pos _
    rw [q_unit]
    refine ⟨hc,by omega,?_⟩
    rw [coeff, ite_eq_right he, show v j = _ from rfl, map_mul, map_mul, map_pow]
    refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_pow_le_of_le _ hp) du)) hd).trans ?_)
    omega
  · ext j
    rw [stretch_coeff, coeff_C_mul, coeff]
    split
    · subst j
      rw [q_unit, mul_one]
    · rename_i he
      by_cases hj : j ∈ (φ i).support
      · have hg := (h.off i j hj he).2.1
        have pow : pi0 ^ q p j = pi0 ^ (q p j - (aux p i + rawWt p i)) *
            (pi0 ^ aux p i * pi0 ^ rawWt p i) := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel hg]
        unfold v
        rw [pow, ← hu]
        ac_rfl
      · simp [v, notMem_support_iff.mp hj]

#print axioms normalize_slot
end
end Buchi.S7
