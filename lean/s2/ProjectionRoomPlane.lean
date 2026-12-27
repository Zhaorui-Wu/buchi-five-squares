import ProjectionRoomBudget
import ProjectFront

open Buchi.S4 Buchi.S4.Window Buchi.S5 MvPolynomial
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ

/-- Keep the divisor of the actual eliminant long enough to charge a
later shear by the full degree cap B, not the degree of the base equation. -/
theorem projected_room {R : Type} [CommRing R] [IsDomain R]
    {Y : Roots} {H : ℕ} {a : Fin 5 → R} {A : Plane}
    (hY : RootBounds Y H) (p : Lift a (fun j => (Y j : ℤ)) A)
    (ha : A ≠ 0) (hd : A.totalDegree ≤ 16*M)
    (hc : coeffMass A ≤ Real.exp (betaH H + 3*((16*M:ℕ):ℝ)))
    (i : Fin 5) (hi : i = 0 ∨ i = 1) (t : ℕ) (ht : 1 ≤ t) (hu : t ≤ U (16*M)) :
    ∃ F : Plane, Projected a Y H i t F ∧
      1 + coeffLogSup F + 3*(B:ℝ)^2 ≤ L (Real.log H) := by
  have hb := betaH_nonneg (le_trans (by decide : 1 ≤ 100) hY.large)
  have hv := Radical.V_mass ht hu
  have hz := Radical.V_projection t a p.sq
  have hj : ∃ J : Plane, J ≠ 0 ∧ J.totalDegree ≤ 16*(16*M) ∧
      coeffMass J ≤ ProjectionFactor.W (16*M) (betaH H) ∧ aeval ![a i,Z t a] J = 0 := by
    rcases hi with rfl | rfl
    · obtain ⟨J,hn,hj,hb,he⟩ := project_eliminant_budget A (Radical.V t) (16*M) (betaH H)
        hb ha (fun x y => Radical.V_ne t x y) hd (Radical.V_degree t) hc hv
      exact ⟨J,hn,hj,hb,he _ _ _ p.base hz⟩
    · obtain ⟨J,hn,hj,hb,he⟩ := project_eliminant_budget_swap A (Radical.V t) (16*M) (betaH H)
        hb ha (fun x y => Radical.V_ne t x y) hd (Radical.V_degree t) hc hv
      exact ⟨J,hn,hj,hb,he _ _ _ p.base hz⟩
  obtain ⟨J,hn,hj,hw,he⟩ := hj
  have dJ : J.totalDegree ≤ B := hj.trans (by decide +kernel)
  obtain ⟨F,hF,hdiv,hφ,hv,hpos,hdF,hL⟩ := bounded_component
    (aeval ![a i,Z t a] : Plane →ₐ[ℤ] R).toRingHom (Y i) (Z t (fun j => (Y j : ℤ)))
    (specialize_projection a _ p.spec i t) J (Real.log H) hn he dJ hw
  refine ⟨F,⟨hF,hφ,hv,hpos,hdF,hL,physical ht _ (fun j => Int.natCast_nonneg _) ?_⟩,
    ProjectionFactor.coeffLogSup_room _ hdiv hn dJ hw⟩
  exact ⟨4,le_of_eq (congrArg Int.ofNat hY.last.symm)⟩

#print axioms projected_room
end
end Buchi.S2
