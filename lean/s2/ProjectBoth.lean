import ProjectSliceBudget
import ProjectFactorPoint
import ProjectSpecialize
import ProjectChoicePoint
import RadicalVEval
import RadicalVMonic
import RadicalVDegree
import WindowFront

open MvPolynomial Buchi.S4 Buchi.S4.Window
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ

/-- The generic five coordinates and their common specialization. -/
structure Lift {R : Type} [CommRing R] (a : Fin 5 → R) (v : Fin 5 → ℤ) (A : Plane) : Prop where
  spec : ∀ P : MvPolynomial (Fin 5) ℤ, aeval a P = 0 → eval v P = 0
  base : aeval ![a 0,a 1] A = 0
  sq : ∀ i : Fin 5, 2 ≤ i.val →
    (a i)^2 = (1-(i.val:R))*(a 0)^2 + (i.val:R)*(a 1)^2 + (i.val:R)*(i.val-1:R)

theorem project_both {R : Type} [CommRing R] [IsDomain R]
    {a : Fin 5 → R} {v : Fin 5 → ℤ} {A : Plane} (p : Lift a v A)
    (i : Fin 5) (hi : i = 0 ∨ i = 1) (H t : ℕ)
    (hb : 0 ≤ betaH H) (ha : A ≠ 0) (da : A.totalDegree ≤ 16*M)
    (ca : coeffMass A ≤ Real.exp (betaH H + 3 * ((16*M:ℕ):ℝ)))
    (cv : coeffMass (Radical.V t) ≤ (1+17*(U (16*M):ℝ)^4)^8) :
    ∃ F : Plane, Irreducible F ∧ aeval ![a i,Z t a] F = 0 ∧
      eval ![v i,Z t v] F = 0 ∧ 0 < F.totalDegree ∧ F.totalDegree ≤ B ∧
      1 + coeffLogSup F ≤ L (Real.log H) := by
  have hz := Radical.V_projection t a p.sq
  have hj : ∃ J : Plane, J ≠ 0 ∧ J.totalDegree ≤ 16*(16*M) ∧
      coeffMass J ≤ ProjectionFactor.W (16*M) (betaH H) ∧ aeval ![a i,Z t a] J = 0 := by
    rcases hi with rfl | rfl
    · obtain ⟨J,hn,hd,hc,he⟩ := project_eliminant_budget A (Radical.V t) (16*M) (betaH H)
        hb ha (fun x y => Radical.V_ne t x y) da (Radical.V_degree t) ca cv
      exact ⟨J,hn,hd,hc,he _ _ _ p.base hz⟩
    · obtain ⟨J,hn,hd,hc,he⟩ := project_eliminant_budget_swap A (Radical.V t) (16*M) (betaH H)
        hb ha (fun x y => Radical.V_ne t x y) da (Radical.V_degree t) ca cv
      exact ⟨J,hn,hd,hc,he _ _ _ p.base hz⟩
  obtain ⟨J,hn,hd,hc,he⟩ := hj
  obtain ⟨F,hF,_,hφ,hv,hpos,hdF,hL⟩ := bounded_component
    (aeval ![a i,Z t a] : Plane →ₐ[ℤ] R).toRingHom (v i) (Z t v)
    (specialize_projection a v p.spec i t) J (Real.log H) hn he
    (hd.trans (by decide +kernel : 16*(16*M) ≤ B)) hc
  exact ⟨F,hF,hφ,hv,hpos,hdF,hL⟩

#print axioms project_both
end
end Buchi.S2
