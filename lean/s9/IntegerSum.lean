import PairTwice
namespace Buchi.S9.Iterated
open MvPolynomial
noncomputable section

variable {m : ℕ} (p : ℕ) [Fact p.Prime]

/-- These coefficients are universal integers, not polynomials in the
    original slots. This is stronger than mere ideal membership. -/
def mult (a : Increments m →₀ ℕ) (b : Both m →₀ ℕ) : ℤ :=
  (compose p ℤ m (monomial a 1)).coeff b

theorem mult_charge (a : Increments m →₀ ℕ) (b : Both m →₀ ℕ)
    (h : mult p a b ≠ 0) :
    wt p a ≤ Finsupp.weight (bothCost p) b := by
  by_contra hn
  apply h
  apply (Ideal.mem_bot.mp)
  refine coeff_mem p _ _ _ ?_ b le_rfl
  intro i _ hi
  have hai : a ≠ i := by rintro rfl; exact hn hi
  simp [coeff_monomial,hai]

variable {R : Type} [CommRing R]
theorem compose_map (f : ℤ →+* R) (g : MvPolynomial (Increments m) ℤ) :
    map f (compose p ℤ m g) = compose p R m (map f g) := by
  suffices (map f).comp (compose p ℤ m) = (compose p R m).comp (map f) from
    DFunLike.congr_fun this g
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    simp [compose]
  · intro i
    have he (l b) : WittVector.map (map f) (vector p ℤ m l b) = vector p R m l b := by
      apply WittVector.ext
      intro j
      by_cases hj : j ≤ m <;> simp [vector,hj]
    have eq := congrArg (fun x => x.coeff i.2.val)
      (show WittVector.map (map f)
          (vector p ℤ m false i.1 + vector p ℤ m true i.1) =
        vector p R m false i.1 + vector p R m true i.1 by rw [map_add,he,he])
    simp only [RingHom.comp_apply,compose,eval₂Hom_X',map_X]
    exact eq

theorem integer_sum (g : MvPolynomial (Increments m) R) (b : Both m →₀ ℕ) :
    (compose p R m g).coeff b =
      ∑ a ∈ g.support, g.coeff a * (mult p a b : R) := by
  conv_lhs => rw [g.as_sum, map_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he := compose_map p (Int.castRingHom R) (monomial a 1)
  rw [map_monomial,map_one (Int.castRingHom R)] at he
  have hm : monomial a (g.coeff a) = C (g.coeff a) * monomial a (1:R) := by
    rw [C_mul_monomial,mul_one]
  have hc (x : R) : compose p R m (C x) = C x := by simp [compose]
  rw [hm, map_mul,hc,← he,coeff_C_mul,coeff_map]
  rfl

#print axioms integer_sum
#print axioms mult_charge
end
end Buchi.S9.Iterated
