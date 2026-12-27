import Mathlib

open Polynomial
namespace Buchi.S9
noncomputable section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

/-- Expand only the x-coordinate of the original curve c(X,Y). -/
def curveStar (P : ℕ) (c : k[X][X]) : k[X][X] :=
  c.map (expand k P).toRingHom

/-- Nonvanishing in the thickening variable descends to the v-derivative
    on the smaller bivariate ring. -/
theorem curveStar_derivative (p a : ℕ) [Fact p.Prime] [CharP k p]
    (F : (MvPolynomial σ k[X])[X]) (c : k[X][X]) (hy : F.derivative ≠ 0)
    (hc : expand _ (p^a) (c.map MvPolynomial.C) = F^(p^a)) :
    c.derivative ≠ 0 := by
  let R := MvPolynomial σ k[X]
  have he : c.map MvPolynomial.C = F.map (iterateFrobenius R p a) := by
    apply expand_injective (pow_pos (Fact.out : p.Prime).pos a)
    rw [hc, ← map_expand, map_iterateFrobenius_expand]
  intro hz
  have h := congrArg derivative he
  rw [derivative_map, derivative_map, hz, Polynomial.map_zero] at h
  apply hy
  apply Polynomial.map_injective _ (iterateFrobenius_inj R p a)
  rw [Polynomial.map_zero]
  exact h.symm

/-- A generic point on C(x^P,v) with the indicated kernel automatically
    has transcendental x and gives a simple root over k(x^P). -/
theorem curve_chart (P : ℕ) (x v : K) (c : k[X][X])
    (hy : (curveStar P c).derivative ≠ 0)
    (hker : ∀ f : k[X][X], eval₂RingHom (aeval x).toRingHom v f = 0 ↔ curveStar P c ∣ f) :
    Transcendental k x ∧
    ∃ f : (IntermediateField.adjoin k ({x^P} : Set K))[X],
      aeval v f = 0 ∧ aeval v f.derivative ≠ 0 := by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := h
    have hd : curveStar P c ∣ C g := (hker _).mp (by simpa using he)
    have hdeg := natDegree_le_of_dvd hd (C_ne_zero.mpr hg)
    rw [natDegree_C] at hdeg
    exact hy (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero hdeg))
  · let S := IntermediateField.adjoin k ({x^P} : Set K)
    let y : S := ⟨x^P,IntermediateField.mem_adjoin_simple_self k _⟩
    let β : k[X] →+* S := (aeval y).toRingHom
    have hm : (algebraMap S K).comp β =
        (aeval (R := k) x).toRingHom.comp (expand k P).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        simp [β]
      · simp [β,y]
    have h (g : k[X][X]) : aeval v (g.map β) =
        eval₂RingHom (aeval x).toRingHom v (curveStar P g) := by
      rw [aeval_def,eval₂_map,hm,curveStar,coe_eval₂RingHom,eval₂_map]
    refine ⟨c.map β, ?_, ?_⟩
    · rw [h, hker]
    · rw [derivative_map,h]
      intro hz
      apply hy
      apply dvd_derivative_iff.mp
      rw [curveStar, derivative_map]
      exact (hker _).mp hz

#print axioms curve_chart
end
end Buchi.S9
