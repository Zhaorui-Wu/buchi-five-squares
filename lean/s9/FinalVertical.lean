import FinalLift
import VerticalPrime
open Polynomial
namespace Buchi.S9
variable {R : Type} [CommRing R] [IsDomain R]

/-- The degree-controlled lift survives in the *prime* vertical quotient. -/
theorem liftVertical (m p a : ℕ) [Fact p.Prime] [CharP R p]
    (F Q Cstar : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0) (hq : ¬ F ∣ Q)
    (hc : expand R (p^a) Cstar = F ^ (p^a))
    (s : Set (Slots R m)) (L V : Slots R m)
    (h : MvPolynomial.C Q = L + MvPolynomial.C F * V)
    (ρ : R →+* R[X]) (d e : ℕ)
    (df : (rawScale ρ m p (MvPolynomial.C F)).natDegree ≤ d)
    (dq : (rawScale ρ m p (MvPolynomial.C Q)).natDegree ≤ e)
    (dv : (rawScale ρ m p V).natDegree ≤ e)
    (dl : L ∈ bounded (rawScale ρ m p) s e) :
    Prime Cstar ∧ ∃ (G : R[X]) (B W : Slots R m), ¬ Cstar ∣ G ∧
      MvPolynomial.C (expand R (p^a) G) = B + MvPolynomial.C (expand R (p^a) Cstar) * W ∧
      (rawScale ρ m p (MvPolynomial.C (expand R (p^a) G))).natDegree ≤
        (p^a-1)*d + e - (p^a-1) ∧
      B ∈ bounded (rawScale ρ m p) (derived (wittShift R m p) s (p^a-1))
        ((p^a-1)*d + e) ∧
      (rawScale ρ m p W).natDegree ≤ e - (p^a-1) := by
  obtain ⟨G,B,W,hn,hg,hG,hB,hW⟩ := liftBounded m p a F Q hf hy hq s L V h ρ d e df dq dv dl
  refine ⟨vertical_prime p a F Cstar hf hy hc,G,B,W,
    mt (vertical_dvd_iff p a F Cstar hf hy hc G).mp hn,?_,hG,hB,hW⟩
  rw [hc, map_pow]
  exact hg

#print axioms liftVertical
end Buchi.S9
