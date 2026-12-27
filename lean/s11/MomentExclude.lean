import WitnessFamily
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

theorem moment_exclude (ι : k[X][X] →+* S) (σ : S →+* S[X]) (s : Set S)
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
    (N g : ℕ) (hn : R ≤ N) (hg : g ≤ N-R+1)
    (dT : (σ T).natDegree ≤ P) (hB : ι B₀ ∈ scaledSpan σ s (R*P))
    (K : ℕ) (hd : 5*R^2 + (2*R+1)*N ≤ K) (hK : R+N ≤ K)
    (w : S → ℝ) (cap : ℝ)
    (hw : ∀ (lam : Fin (D+1) → k) (r : Fin (D+1)) (Q : k[X][X]),
      (∀ j ∈ Q.support, (Q.coeff j).natDegree+j < R) →
      w (momentRow lam V r.val ^ N * ι Q) ≤ cap) :
    ∃ Q ∈ family ι σ b (stepTwo σ s T g K P w cap) R N K P, ¬ F ∣ Q := by
  have sub : s ⊆ insert (T^g) s := Set.subset_insert _ _
  obtain ⟨Q,lam,r,hq,hfQ,dq,hℓ,dL,hEq⟩ :=
    remove_component ι σ _ a b F i R P D hR hD hf hpt hi B₀ hb dv db deg U T V W
      hι hσ hdeg dV dW dU dY (fun j hj => scaled_subset sub (hV j hj))
      (scaled_subset sub hT) hdet N g hn hg (Set.mem_insert _ _) dT (scaled_subset sub hB)
  refine ⟨Q,⟨hq, fun j hj => (dq j hj).le.trans (Nat.le_self_pow (by decide) R),
    _, hℓ, dL, scaled_mono (Nat.zero_le _) (scaled_gen ?_)⟩,hfQ⟩
  refine Or.inr ⟨scaled_mono (Nat.mul_le_mul_right P hd) hEq, ?_, hw lam r Q dq⟩
  rw [map_mul]
  refine natDegree_mul_le.trans ((Nat.add_le_add dL (hdeg Q dq)).trans ?_)
  rw [← Nat.add_mul,add_comm N R]
  exact Nat.mul_le_mul_right P hK

#print axioms moment_exclude
end
end Buchi.S11
