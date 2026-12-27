import Mathlib

open MvPolynomial
namespace Buchi.S2

variable {K : Type} [Field K] [CharZero K]
    {F : MvPolynomial (Fin 2) ℚ} {G : MvPolynomial (Fin 2) K} {v : Fin 2 → ℚ}

/-- Conjugating a factor preserves both the rational equation it divides
and any rational point on it. -/
theorem project_conjugate (σ : K ≃ₐ[ℚ] K) (hi : Irreducible G)
    (hd : G ∣ MvPolynomial.map (algebraMap ℚ K) F)
    (he : eval (fun i => (v i : K)) G = 0) :
    Irreducible (MvPolynomial.map σ.toRingHom G) ∧
    MvPolynomial.map σ.toRingHom G ∣ MvPolynomial.map (algebraMap ℚ K) F ∧
    eval (fun i => (v i : K)) (MvPolynomial.map σ.toRingHom G) = 0 := by
  refine ⟨hi.map (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv),?_,?_⟩
  · have h := map_dvd (MvPolynomial.map σ.toRingHom) hd
    rw [MvPolynomial.map_map,show σ.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K from
      RingHom.ext (fun q => σ.commutes q)] at h
    exact h
  · have hfix : σ.toRingHom ∘ (fun i => (v i : K)) = (fun i => (v i : K)) :=
      funext fun i => map_ratCast σ.toRingHom (v i)
    have h := MvPolynomial.eval₂_comp σ.toRingHom (fun i => (v i : K)) G
    rw [he,map_zero,hfix] at h
    exact (MvPolynomial.eval_map _ _ _).trans h.symm

#print axioms project_conjugate
end Buchi.S2
