import NormalizeLeading
import SignCaps
import FinalSign

open Polynomial Buchi.S9 BuchiS8
namespace Buchi.S11

variable {k S L : Type} [Field k] [CommRing S] [Algebra k S] [Field L]

theorem scaled_vanish (b : S →+* L) {σ : S →+* S[X]} {s : Set S} {d : ℕ}
    (hv : ∀ x ∈ s, b x = 0) {x : S} (hx : x ∈ scaledSpan σ s d) : b x = 0 := by
  unfold scaledSpan at hx
  induction hx using AddSubmonoid.closure_induction with
  | zero => exact map_zero _
  | add x y _ _ ex ey => rw [map_add, ex, ey, add_zero]
  | mem x hx =>
    obtain ⟨g,hg,u,rfl,_⟩ := hx
    rw [map_mul, hv _ hg, mul_zero]

/-- Normalize the heavy-coordinate projection using a scalar multiplier,
then apply the final signed-divisor test with the fixed numerical budgets. -/
theorem sign_from_projection (σ : S →+* S[X]) (b : S →+* L) (s : Set S)
    (ι : k[X][X] →+* S) (P : ℕ) (A : k[X]) (U : S) (w : S → ℝ)
    (hι : ∀ c : k, ι (C (C c)) = algebraMap k S c)
    (hσ : ∀ c : k, (σ (algebraMap k S c)).natDegree ≤ 0)
    (ha : A ≠ 0) (da : A.natDegree ≤ projD)
    (bu : b U ≠ 0) (du : (σ U).natDegree ≤ (R*N₀+R)*P)
    (hs : U*ι (C A) ∈ scaledSpan σ s (d₀*P))
    (wx : 1 ≤ w (ι (C X))) (hw : CostBound k w)
    (hc : ∀ (n : ℕ) (z : S), (σ z).natDegree ≤ n*P → w z ≤ 4*(M₁:ℝ)*n)
    (bx : b (ι (C X)) ≠ 0) (by' : b (ι X) ≠ 0)
    (dx : (σ (ι (C X))).natDegree ≤ P) (dy : (σ (ι X)).natDegree ≤ P)
    (hv : ∀ x ∈ s, b x = 0) :
    ∃ z ∈ last σ s (ι (C X)) (ι X) lastK primeK P w, b z ≠ 0 := by
  obtain ⟨c, Z, _, he, dz, hwz, hz⟩ :=
    normalize_leading A ha (ι (C X)) σ (ι.comp C) hι rfl dx hσ w hw wx
  have hu : U*(algebraMap k S c * ι (C A)) ∈ scaledSpan σ s (d₀*P) := by
    have h := scaled_mul (hσ c) hs
    rw [zero_add, mul_left_comm] at h
    exact h
  obtain ⟨hj, hjd, ht, hk, hcost⟩ := sign_caps _ da
  refine final_sign σ b s U (ι (C X)) (ι X) _ Z lastK jStar A.natDegree P primeK d₀
    (R*N₀+R) w 1 hjd ht hk he bu bx by' (scaled_vanish b hv hu) hu du dx dy dz
    hw.mul_le hw.neg_le hw.one_le ?_ ?_ hj
  · exact (Nat.eq_zero_or_pos A.natDegree).imp hz hwz
  · rw [mul_one]
    exact (add_le_add_left (hc _ _ du) _).trans hcost

#print axioms scaled_vanish
#print axioms sign_from_projection
end Buchi.S11
