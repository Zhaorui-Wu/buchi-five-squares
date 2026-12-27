import SecondSupport
import FirstPlane

open Polynomial
namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k]

/-- Scaling the variables introduces a single power of the grading parameter
    in a homogeneous product. Over a domain the width of its degree interval
    is additive, so each factor is homogeneous as well. -/
theorem weighted_factor {σ : Type} {w : σ → ℕ} {d : ℕ}
    {A B : MvPolynomial σ k} (hn : A * B ≠ 0)
    (h : MvPolynomial.IsWeightedHomogeneous w (A * B) d) :
    ∃ a, MvPolynomial.IsWeightedHomogeneous w A a := by
  let τ := slotScale (C : k →+* k[X]) w
  have he : τ (A * B) = monomial d (A * B) := by
    rw [← C_mul_X_pow_eq_monomial, mul_comm (C _)]
    exact weightedDilation τ C X (by intro r; simp [τ,slotScale])
      (by intro i; simp [τ,slotScale]) h
  rw [map_mul] at he
  have hn' : τ A * τ B ≠ 0 := by
    rw [he, ← C_mul_X_pow_eq_monomial]
    exact mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ X_ne_zero)
  have ha := left_ne_zero_of_mul hn'
  have hb := right_ne_zero_of_mul hn'
  have hd : (τ A * τ B).natDegree = (τ A * τ B).natTrailingDegree := by
    rw [he, natDegree_monomial_eq _ hn, natTrailingDegree_monomial hn]
  rw [natDegree_mul ha hb, natTrailingDegree_mul ha hb] at hd
  refine ⟨(τ A).natDegree,?_⟩
  intro e hne
  have hm : (τ A).coeff (Finsupp.weight w e) ≠ 0 := by
    intro hz
    have hc := slotScale_coeff C w A e (Finsupp.weight w e)
    change ((τ A).coeff _).coeff e = _ at hc
    rw [hz, mul_comm, coeff_C_mul_X_pow] at hc
    simp at hc
    exact hne hc.symm
  have hu := le_natDegree_of_ne_zero hm
  have hl := natTrailingDegree_le_of_ne_zero hm
  have ht := natTrailingDegree_le_natDegree (τ B)
  omega

private theorem second_unit {p a : ℕ} {A : SecondSlots k}
    (ha : MvPolynomial.IsWeightedHomogeneous (secondWeight p) A a)
    (hu : IsUnit (flattenSecond k A)) (hz : ¬ MvPolynomial.X none ∣ A) :
    IsUnit A := by
  have h := hu.map (unpackSecond k)
  rw [unpack_flatten_second] at h
  obtain ⟨r,hr,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  have hx : MvPolynomial.IsWeightedHomogeneous (secondWeight p)
      (MvPolynomial.X none : SecondSlots k) 1 :=
    MvPolynomial.isWeightedHomogeneous_X k (secondWeight p) none
  have hpow : MvPolynomial.IsWeightedHomogeneous (secondWeight p)
      (MvPolynomial.C r * MvPolynomial.X none ^ a) a := by
    simpa using (hx.pow a).C_mul r
  have hA := dehom_second_injective ha hpow (by rw [he]; simp [dehomAtOne])
  rw [hA] at hz ⊢
  cases a with
  | zero => simpa using hr.map (MvPolynomial.C : k →+* SecondSlots k)
  | succ n => exact (hz (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) _)).elim

/-- A lift without a spare factor z is prime, and the missing affine
    positive slots also disappear from its homogeneous representative. -/
theorem second_prime (p : ℕ) (F : k[X][X]) (hf : Prime F) (H : SecondSlots k) (d : ℕ)
    (h : MvPolynomial.IsWeightedHomogeneous (secondWeight p) H d)
    (he : flattenSecond k H = F.map MvPolynomial.C)
    (hz : ¬ MvPolynomial.X none ∣ H) :
    Prime H ∧ H ∈ MvPolynomial.supported k secondRetained := by
  have hp : Prime (flattenSecond k H) := he.symm ▸ prime_free 21 F hf
  refine ⟨UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_, second_supported p F H d h he⟩
  refine ⟨fun hu => hp.not_isUnit (hu.map _),?_⟩
  intro A B hAB
  have hn : H ≠ 0 := fun h0 => hz (h0.symm ▸ dvd_zero _)
  have factor {T : SecondSlots k} (ht : T ∣ H) (hu : IsUnit (flattenSecond k T)) :
      IsUnit T := by
    obtain ⟨V,hv⟩ := ht
    obtain ⟨a,ha⟩ := weighted_factor (hv ▸ hn : T * V ≠ 0)
      (hv ▸ h : MvPolynomial.IsWeightedHomogeneous (secondWeight p) (T * V) d)
    exact second_unit ha hu (fun hd => hz (hd.trans ⟨V,hv⟩))
  have hmul := congrArg (flattenSecond k) hAB
  rw [map_mul] at hmul
  exact (hp.irreducible.isUnit_or_isUnit hmul).imp
    (factor ⟨B,hAB⟩) (factor ⟨A,hAB.trans (mul_comm _ _)⟩)

/-- Remove any padding power of z without changing the affine curve.
    The number of removed factors is exactly the decrease in weight. -/
theorem exists_second_prime (p : ℕ) (F : k[X][X]) (hf : Prime F)
    (H : SecondSlots k) (d : ℕ)
    (h : MvPolynomial.IsWeightedHomogeneous (secondWeight p) H d)
    (he : flattenSecond k H = F.map MvPolynomial.C) :
    ∃ d' ≤ d, ∃ H' : SecondSlots k, Prime H' ∧
      MvPolynomial.IsWeightedHomogeneous (secondWeight p) H' d' ∧
      flattenSecond k H' = F.map MvPolynomial.C ∧
      H' ∈ MvPolynomial.supported k secondRetained ∧ ¬ MvPolynomial.X none ∣ H' ∧
      H = H' * MvPolynomial.X none ^ (d-d') := by
  induction d using Nat.strong_induction_on generalizing H with
  | h d ih =>
    by_cases hz : MvPolynomial.X none ∣ H
    · obtain ⟨A,hA⟩ := hz
      rw [mul_comm] at hA
      have hn : H ≠ 0 := by
        have hp : Prime (flattenSecond k H) := he.symm ▸ prime_free 21 F hf
        exact fun h0 => hp.ne_zero (by rw [h0,map_zero])
      rw [hA] at hn h he ⊢
      obtain ⟨a,ha⟩ := weighted_factor hn h
      have hx : MvPolynomial.IsWeightedHomogeneous (secondWeight p)
          (MvPolynomial.X none : SecondSlots k) 1 :=
        MvPolynomial.isWeightedHomogeneous_X k (secondWeight p) none
      have hd : d = a + 1 := h.inj_right hn (ha.mul hx)
      rw [map_mul,show flattenSecond k (MvPolynomial.X none) = 1 by simp [flattenSecond],
        mul_one] at he
      obtain ⟨d',hd',H',hp,hg,hf',ht,hz',he'⟩ := ih a (by omega) A ha he
      refine ⟨d',by omega,H',hp,hg,hf',ht,hz',?_⟩
      rw [he',show d-d' = a-d'+1 by omega,pow_succ,mul_assoc]
    · obtain ⟨hp,ht⟩ := second_prime p F hf H d h he hz
      exact ⟨d,le_rfl,H,hp,h,he,ht,hz,by simp⟩

#print axioms second_prime
#print axioms exists_second_prime

end
end Buchi.S9
