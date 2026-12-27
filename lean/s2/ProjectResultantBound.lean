import ProjectResultant
import ProjectSliceDet

/-! The eliminant in §2, with nonvanishing, both bounds (P) and
specialization at every common zero in the same statement. -/

open Polynomial
namespace Buchi.S2
noncomputable section

local notation "B" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 3) ℤ

theorem project_eliminant (A : B) (V : T) (m : ℕ) (A₀ V₀ : ℝ)
    (ha : A ≠ 0)
    (hV : ∀ {S : Type} [CommRing S] [Nontrivial S] (x y : S),
      MvPolynomial.aeval ![C x,C y,X] V ≠ 0)
    (da : A.totalDegree ≤ m) (dv : V.totalDegree ≤ 8)
    (a : 1 ≤ A₀) (v : 1 ≤ V₀)
    (ca : coeffMass A ≤ A₀) (cv : coeffMass V ≤ V₀) :
    ∃ J : B, J ≠ 0 ∧ J.totalDegree ≤ 16*m ∧
      coeffMass J ≤ ((m+8).factorial : ℝ)*A₀^8*V₀^m ∧
      ∀ {S : Type} [CommRing S] (x y z : S), MvPolynomial.aeval ![x,y] A = 0 →
        MvPolynomial.aeval ![x,y,z] V = 0 → MvPolynomial.aeval ![x,z] J = 0 := by
  obtain ⟨hd,hc⟩ := slice_resultant_eight A V m A₀ V₀ a v da dv ca cv
  have hv := (sliceV_natDegree V).trans dv
  refine ⟨_,project_resultant_ne_zero (sliceA_ne_zero ha) hv hV,hd,hc,?_⟩
  intro S _ x y z he hf
  exact project_resultant_zero hv (by decide) he hf

#print axioms project_eliminant
end
end Buchi.S2
