import RestoreMoment
import FactorLocalization
import MomentSplit
import MomentDegrees
import MomentScaled
open Polynomial Buchi.S9
namespace Buchi.S11
noncomputable section
variable {k E L S : Type} [Field k] [Field E] [Field L] [CommRing S] [Algebra k S]

theorem extract_row (ι : k[X][X] →+* S) (σ : S →+* S[X]) (s : Set S)
    (a : k[X][X] →+* E) (b : S →+* L) (F : k[X][X]) (i : k)
    (R P D : ℕ) (hR : 2 ≤ R) (hD : D+1 ≤ R)
    (hf : Prime F) (hpt : a F = 0) (hi : a (C (X - C i)) ≠ 0)
    (df : ∀ j ∈ F.support, (F.coeff j).natDegree+j < R) (deg : F.natDegree ≤ D)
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
    (hdet : (Matrix.of (fun r j : Fin (D+1) => b (V (r.val+j.val)))).det ≠ 0) :
    ∃ (lam : Fin (D+1) → k) (r : Fin (D+1)) (B A : S),
      let ℓ := momentRow lam V r.val
      b ℓ ≠ 0 ∧ (σ ℓ).natDegree ≤ P ∧ (σ B).natDegree ≤ R*P ∧
      (σ A).natDegree ≤ 2*R*P ∧ ℓ - (B*ι F + T*A) ∈ scaledSpan σ s (2*R*P) := by
  obtain ⟨A,lam,hlam,dA,hA⟩ := moment_split_fin F i R df D deg a hf hpt hi
  obtain ⟨r,hr⟩ := moment_row_nonzero b lam V hlam hdet
  obtain ⟨dL,dB,dDiff,dProd⟩ :=
    moment_degrees σ lam V W U (ι X) (ι A) r hR hD hσ dV dW dU dY (hdeg A dA)
  have eq := congrArg ι hA
  simp only [map_add,map_mul,map_sum,map_pow,hι] at eq
  refine ⟨lam,r,_,_,hr,dL,dB,dDiff,?_⟩
  exact moment_row_scaled σ s lam V W r.val U (ι X) T _ _ _ _
    (fun t => (hσ t).le) (fun j => hV _ (by omega)) eq hT dProd

#print axioms extract_row
end
end Buchi.S11
