import BoundedSpan
import Covariance
import TaylorBridge
open Polynomial
namespace Buchi.S9
variable {R : Type} [CommRing R] [IsDomain R]

/-- A single bounded representation for the witness at v=y^P.
    Use the same raw grading on the left, all individual products,
    all individual multipliers and the quotient. No finite enumeration. -/
theorem liftBounded (m p a : ℕ) [Fact p.Prime] [CharP R p]
    (F Q : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0) (hq : ¬ F ∣ Q)
    (s : Set (Slots R m)) (L V : Slots R m)
    (h : MvPolynomial.C Q = L + MvPolynomial.C F * V)
    (ρ : R →+* R[X]) (d e : ℕ)
    (df : (rawScale ρ m p (MvPolynomial.C F)).natDegree ≤ d)
    (dq : (rawScale ρ m p (MvPolynomial.C Q)).natDegree ≤ e)
    (dv : (rawScale ρ m p V).natDegree ≤ e)
    (dl : L ∈ bounded (rawScale ρ m p) s e) :
    ∃ (G : R[X]) (B W : Slots R m), ¬ F ∣ expand R (p^a) G ∧
      MvPolynomial.C (expand R (p^a) G) = B + MvPolynomial.C F ^ (p^a) * W ∧
      (rawScale ρ m p (MvPolynomial.C (expand R (p^a) G))).natDegree ≤
        (p^a-1)*d + e - (p^a-1) ∧
      B ∈ bounded (rawScale ρ m p) (derived (wittShift R m p) s (p^a-1))
        ((p^a-1)*d + e) ∧
      (rawScale ρ m p W).natDegree ≤ e - (p^a-1) := by
  have ht := congrArg (wittShift R m p) h
  rw [map_add, map_mul, shiftBase, shiftBase] at ht
  obtain ⟨G, hn, he, hg⟩ := thicken_y_map p a F Q hf hy hq
    MvPolynomial.C (wittShift R m p L) (wittShift R m p V) ht
  have ha := (witt_degree ρ m p _ _ df).pow (p^a-1)
  have hb := witt_degree ρ m p _ _ dq
  rw [shiftBase] at ha hb
  refine ⟨G, _, _, hn, hg, ?_, shift_bounded _ (witt_comm ρ m p) _ _ _ _ ha dl,
    (witt_degree ρ m p _ _ dv).term _⟩
  rw [← he, ← yShift_coeff, yShift, Polynomial.map_mul, Polynomial.map_pow,
    taylor_mul, taylor_pow, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow]
  exact (ha.mul hb).term _

#print axioms liftBounded
end Buchi.S9
