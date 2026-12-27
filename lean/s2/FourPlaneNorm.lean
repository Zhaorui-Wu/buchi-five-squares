import FourPlaneProduct
import FourConjugates
import FourPlaneLanding

namespace Buchi.S2.FourKind
noncomputable section
open MvPolynomial WeierstrassCurve.Affine
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]

/-- The chart of the four-root curve with last coordinate 1. -/
structure Lift (r : FourKind) (u v w x y : R) : Prop where
  hx : x = r.k*u^2
  hy : y = r.ell*u*v*w
  hv : ((r.k:R)+r.c)*v^2 = x+r.c
  hw : ((r.k:R)+r.e)*w^2 = x+r.e

/-- Existence of a single specialization away from the projected section. -/
def Away (r : FourKind) (G : Ternary K) : Prop :=
  ∃ u v w x y : K, Lift r u v w x y ∧ aeval ![u,v,w] (deckProduct G) ≠ 0

theorem four_norm (r : FourKind) (n : ℕ) (G : Ternary K)
    (hd : G.totalDegree ≤ n) (hn : Away r G) :
    ∃ p q : Polynomial K, regular (r.curveOver K) p q ≠ 0 ∧
    (Algebra.norm (Polynomial K) (regular (r.curveOver K) p q)).natDegree ≤ 4*n ∧
    ∀ (R : Type) [CommRing R] [CharZero R] [IsDomain R] [Algebra K R]
      (u v w x y : R), Lift r u v w x y →
      Polynomial.aeval x p + Polynomial.aeval x q * y = aeval ![u,v,w] (deckProduct G) := by
  obtain ⟨p,q,hp,hq,he⟩ := r.conjugates n (deckProduct G)
    ((deckProduct_degree G).trans (Nat.mul_le_mul_left 4 hd))
  refine ⟨p,q,?_,regular_bound _ hp hq,?_⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := CoordinateRing.smul_basis_eq_zero h
    obtain ⟨u,v,w,x,y,hl,hne⟩ := hn
    have h' := he K u v w x y hl.hx hl.hy hl.hv hl.hw
    rw [eval_deck_trace,h₁,h₂] at h'
    exact hne ((mul_eq_zero.mp (show 4 * aeval ![u,v,w] (deckProduct G) = 0 by
      simpa only [map_zero,mul_zero,zero_mul,zero_add] using h'.symm)).resolve_left (by norm_num))
  intro R _ _ _ _ u v w x y hl
  have h' := he R u v w x y hl.hx hl.hy hl.hv hl.hw
  rw [eval_deck_trace] at h'
  apply mul_left_cancel₀ (show (4 : R) ≠ 0 by norm_num)
  rw [mul_add, ← mul_assoc]
  exact h'

#print axioms four_norm
end
end Buchi.S2.FourKind
