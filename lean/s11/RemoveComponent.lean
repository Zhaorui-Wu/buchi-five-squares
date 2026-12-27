import NoCommonZero
import ExtractRow
import RestoreMoment
import FactorLocalization
import MomentSplit
import MomentDegrees
import MomentScaled
open Polynomial Buchi.S9
namespace Buchi.S11
noncomputable section
variable {k E L S : Type} [Field k] [Field E] [Field L] [CommRing S] [Algebra k S]

theorem remove_component (ι : k[X][X] →+* S) (σ : S →+* S[X]) (s : Set S)
    (a : k[X][X] →+* E) (b : S →+* L) (F : k[X][X]) (i : k)
    (R P D : ℕ) (hR : 2 ≤ R) (hD : D+1 ≤ R)
    (hf : Prime F) (hpt : a F = 0) (hi : a (C (X - C i)) ≠ 0)
    (B₀ : k[X][X]) (hb : B₀ ≠ 0) (dv : F ∣ B₀)
    (db : ∀ j ∈ B₀.support, (B₀.coeff j).natDegree+j < R) (deg : F.natDegree ≤ D)
    (U T : S) (V W : ℕ → S)
    (hι : ∀ t : k, ι (C (C t)) = algebraMap k S t)
    (hσ : ∀ t : k, (σ (algebraMap k S t)).natDegree = 0)
    (hdeg : ∀ A : k[X][X], (∀ j ∈ A.support, (A.coeff j).natDegree+j < R) →
      (σ (ι A)).natDegree ≤ R*P)
    (dV : ∀ j ≤ 2*D, (σ (V j)).natDegree ≤ P)
    (dW : ∀ j ≤ 2*D, (σ (W j)).natDegree ≤ P)
    (dU : (σ U).natDegree ≤ P) (dY : (σ (ι X)).natDegree ≤ P)
    (hV : ∀ j ≤ 2*D, V j - (U * ι X^j + T * W j) ∈ scaledSpan σ s 0)
    (hT : ι (C (X - C i)) - T ∈ scaledSpan σ s 0)
    (hdet : (Matrix.of (fun r j : Fin (D+1) => b (V (r.val+j.val)))).det ≠ 0)
    (N g : ℕ) (hn : R ≤ N) (hg : g ≤ N-R+1) (ht : T^g ∈ s)
    (dT : (σ T).natDegree ≤ P) (hB : ι B₀ ∈ scaledSpan σ s (R*P)) :
    ∃ (Q : k[X][X]) (lam : Fin (D+1) → k) (r : Fin (D+1)),
      let ℓ := momentRow lam V r.val
      Q ≠ 0 ∧ ¬ F ∣ Q ∧ (∀ j ∈ Q.support, (Q.coeff j).natDegree+j < R) ∧
      b (ℓ^N) ≠ 0 ∧ (σ (ℓ^N)).natDegree ≤ N*P ∧
      ℓ^N * ι Q ∈ scaledSpan σ s ((5*R^2 + (2*R+1)*N)*P) := by
  obtain ⟨m,hm,hmR,Q,hq,hfQ,dq⟩ := factor_localization_all hb hf dv db
  have df := factor_degree_lt hb dv db
  obtain ⟨lam,r,B,A,hℓ,dL,dB,dA,hEq⟩ := extract_row ι σ s a b F i R P D hR hD hf hpt hi
    df deg U T V W hι hσ hdeg dV dW dU dY hV hT hdet
  refine ⟨Q,lam,r,?_,hfQ,dq,?_,?_,?_⟩
  · exact fun h => hfQ (h.symm ▸ dvd_zero F)
  · rw [map_pow]
    exact pow_ne_zero _ hℓ
  · rw [map_pow]
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ dL)
  · rw [hq,map_mul,map_pow] at hB
    refine restore_moment σ s _ B _ T A _ R P N m g hR (by omega) (by omega)
      ?_ ht hEq dL dB (hdeg F df) dT dA (hdeg Q dq)
    apply scaled_mono _ hB
    exact Nat.mul_le_mul_right _ ((Nat.le_self_pow (by decide : 2 ≠ 0) R).trans
      (by omega))

#print axioms remove_component
end
end Buchi.S11
