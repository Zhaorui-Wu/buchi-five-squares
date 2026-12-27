import Mathlib

open MvPolynomial

namespace Buchi.S2

/-- Lift the two projected coordinates to polynomials before evaluation,
so the same pair of expressions is used on both sides. -/
private noncomputable def projectPair (i : Fin 5) (t : ℕ) :
    Fin 2 → MvPolynomial (Fin 5) ℤ :=
  ![X i, ∑ j : Fin 5, (t : MvPolynomial (Fin 5) ℤ)^j.val * X j]

private theorem projectPair_aeval {R : Type*} [CommRing R] (a : Fin 5 → R)
    (i : Fin 5) (t : ℕ) (G : MvPolynomial (Fin 2) ℤ) :
    aeval a (bind₁ (projectPair i t) G) =
      aeval ![a i, ∑ j : Fin 5, (t : R)^j.val * a j] G := by
  have he : (fun b => aeval a (projectPair i t b)) =
      ![a i, ∑ j : Fin 5, (t : R)^j.val * a j] := by
    funext b
    fin_cases b <;> simp [projectPair]
  rw [aeval_bind₁, he]

theorem specialize_projection {R : Type*} [CommRing R] (a : Fin 5 → R)
    (v : Fin 5 → ℤ)
    (h : ∀ P : MvPolynomial (Fin 5) ℤ, aeval a P = 0 → eval v P = 0)
    (i : Fin 5) (t : ℕ) (G : MvPolynomial (Fin 2) ℤ)
    (hG : aeval ![a i, ∑ j : Fin 5, (t : R)^j.val * a j] G = 0) :
    eval ![v i, ∑ j : Fin 5, (t : ℤ)^j.val * v j] G = 0 := by
  have hz := h (bind₁ (projectPair i t) G) ((projectPair_aeval a i t G).trans hG)
  exact (projectPair_aeval v i t G).symm.trans hz

#print axioms specialize_projection

end Buchi.S2
