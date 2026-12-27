import SecondFlatten

/-! §9. Weighted homogenization of the second rows before contraction. -/
open Polynomial
namespace Buchi.S9
noncomputable section
variable (k : Type) [Field k] (p : ℕ)

theorem flatten_unpack_second (f : (Slots k 21)[X]) :
    flattenSecond k (unpackSecond k f) = f := by
  suffices (flattenSecond k).comp (unpackSecond k) = RingHom.id _ from DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp [flattenSecond, unpackSecond]
      · simp [flattenSecond, unpackSecond]
    · intro j
      simp [flattenSecond, unpackSecond]
  · simp [flattenSecond, unpackSecond]

/-- Scale before adjoining the second vector: v has weight p^21. -/
private def secondGrade : (Slots k 21)[X] →+* ((Slots k 21)[X])[X] :=
  eval₂RingHom (R := Slots k 21) (S := (Slots k 21)[X][X])
    ((mapRingHom C).comp (rawScale (R := k) C 21 p)) (X^(p^21) * C X)

private theorem secondGrade_expand (f : (Slots k 21)[X]) :
    secondScale k p f = (secondGrade k p f).map
      (MvPolynomial.C.comp (expand _ (p^21)).toRingHom) := by
  suffices secondScale k p =
      (mapRingHom (MvPolynomial.C.comp (expand _ (p^21)).toRingHom)).comp
        (secondGrade k p) from DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro r
        simp [secondGrade, secondScale_apply, pairScale, rawScale]
      · simp [secondGrade, secondScale_apply, pairScale, rawScale]
    · intro j
      simp [secondGrade, secondScale_apply, pairScale, rawScale]
  · simp [secondGrade, secondScale_apply, pairScale, rawScale, mul_pow]

private theorem secondGrade_unpack (f : (Slots k 21)[X]) :
    slotScale C (secondWeight p) (unpackSecond k f) =
      (secondGrade k p f).map (unpackSecond k) := by
  suffices (slotScale C (secondWeight p)).comp (unpackSecond k) =
      (mapRingHom (unpackSecond k)).comp (secondGrade k p) from DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp [secondGrade, unpackSecond, slotScale, rawScale]
      · simp [secondGrade, unpackSecond, slotScale, rawScale, secondWeight]
    · intro j
      simp [secondGrade, unpackSecond, slotScale, rawScale, secondWeight]
  · simp [secondGrade, unpackSecond, slotScale, secondWeight]

variable {k}

/-- Positive p ensures that v ↦ y^(p^21) does not identify distinct monomials. -/
theorem second_unpack_degree (hp : 0 < p) (f : (Slots k 21)[X]) (d : ℕ)
    (hf : (secondScale k p f).natDegree ≤ d) :
    ∀ e ∈ (unpackSecond k f).support, Finsupp.weight (secondWeight p) e ≤ d := by
  have hι : Function.Injective ((MvPolynomial.C : (Slots k 21)[X] →+* PairSlots k 21).comp
      (expand _ (p^21)).toRingHom) :=
    (MvPolynomial.C_injective _ _).comp (expand_injective (pow_pos hp _))
  rw [secondGrade_expand, natDegree_map_eq_of_injective hι] at hf
  have hdeg : (slotScale C (secondWeight p) (unpackSecond k f)).natDegree ≤ d := by
    rw [secondGrade_unpack]
    exact natDegree_map_le.trans hf
  intro e he
  by_contra! h
  have hz := coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt h)
  have hcoeff := slotScale_coeff C (secondWeight p) (unpackSecond k f) e
    (Finsupp.weight (secondWeight p) e)
  rw [hz, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_C_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp he (by simpa using hcoeff.symm)

/-- Pad each monomial to the requested weight with powers of z. -/
theorem second_homogeneous_pos (hp : 0 < p) (f : (Slots k 21)[X]) (d : ℕ)
    (hf : (secondScale k p f).natDegree ≤ d) :
    ∃ H : SecondSlots k, MvPolynomial.IsWeightedHomogeneous (secondWeight p) H d ∧
      flattenSecond k H = f := by
  let g := unpackSecond k f
  let w (e : SecondIdx →₀ ℕ) := Finsupp.weight (secondWeight p) e
  let z : SecondSlots k := MvPolynomial.X none
  have hz : MvPolynomial.IsWeightedHomogeneous (secondWeight p) z 1 :=
    MvPolynomial.isWeightedHomogeneous_X k (secondWeight p) none
  refine ⟨∑ e ∈ g.support, MvPolynomial.monomial e (g.coeff e) * z^(d - w e), ?_, ?_⟩
  · apply MvPolynomial.IsWeightedHomogeneous.sum
    intro e he
    have hle : w e ≤ d := second_unpack_degree p hp f d hf e he
    have hm : MvPolynomial.IsWeightedHomogeneous (secondWeight p)
        (MvPolynomial.monomial e (g.coeff e)) (w e) :=
      MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl
    simpa only [smul_eq_mul, mul_one, Nat.add_sub_of_le hle] using hm.mul (hz.pow (d-w e))
  · have h1 : flattenSecond k z = 1 := by simp [z, flattenSecond]
    simp only [map_sum, map_mul, map_pow, h1, one_pow, mul_one]
    rw [← map_sum, ← g.as_sum]
    exact flatten_unpack_second k f

theorem second_homogeneous [Fact p.Prime] (f : (Slots k 21)[X]) (d : ℕ)
    (hf : (secondScale k p f).natDegree ≤ d) :
    ∃ H : SecondSlots k, MvPolynomial.IsWeightedHomogeneous (secondWeight p) H d ∧
      flattenSecond k H = f :=
  second_homogeneous_pos p (Fact.out : p.Prime).pos f d hf

#print axioms second_homogeneous
end
end Buchi.S9
