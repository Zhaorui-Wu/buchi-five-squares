import ProjectResultantBound
import ProjectionFactorBudget

namespace Buchi.S2
open MvPolynomial ProjectChoice ProjectionFactor Real
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 3) ℤ

/-- The joint eliminant and coefficient estimate (P) from the two
original degree and mass estimates. -/
theorem project_eliminant_budget (A : R) (V : T) (m : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) (ha : A ≠ 0)
    (hV : ∀ {S : Type} [CommRing S] [Nontrivial S] (x y : S),
      aeval ![Polynomial.C x,Polynomial.C y,Polynomial.X] V ≠ 0)
    (da : A.totalDegree ≤ m) (dv : V.totalDegree ≤ 8)
    (ca : coeffMass A ≤ exp (β + 3*(m:ℝ)))
    (cv : coeffMass V ≤ (1 + 17*(U m : ℝ)^4)^8) :
    ∃ J : R, J ≠ 0 ∧ J.totalDegree ≤ 16*m ∧ coeffMass J ≤ W m β ∧
      ∀ {S : Type} [CommRing S] (x y z : S), aeval ![x,y] A = 0 →
        aeval ![x,y,z] V = 0 → aeval ![x,z] J = 0 := by
  have h₁ : 1 ≤ exp (β + 3*(m:ℝ)) := one_le_exp_iff.mpr (by positivity)
  have h₂ : 1 ≤ (1 + 17*(U m : ℝ)^4)^8 :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  obtain ⟨J,hn,hd,hb,hz⟩ := project_eliminant A V m _ _ ha hV da dv h₁ h₂ ca cv
  refine ⟨J,hn,hd,hb.trans_eq ?_,@hz⟩
  rw [W,← pow_mul,← Real.exp_nat_mul,
    show ((8:ℕ):ℝ) * (β + 3 * (m:ℝ)) = 8*β + 24*m by push_cast; ring]

/-- If the second root is the nonconstant coordinate, both A and V
must interchange the first two arguments. Z is not relabelled. -/
theorem project_eliminant_budget_swap (A : R) (V : T) (m : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) (ha : A ≠ 0)
    (hV : ∀ {S : Type} [CommRing S] [Nontrivial S] (x y : S),
      aeval ![Polynomial.C x,Polynomial.C y,Polynomial.X] V ≠ 0)
    (da : A.totalDegree ≤ m) (dv : V.totalDegree ≤ 8)
    (ca : coeffMass A ≤ exp (β + 3*(m:ℝ)))
    (cv : coeffMass V ≤ (1 + 17*(U m : ℝ)^4)^8) :
    ∃ J : R, J ≠ 0 ∧ J.totalDegree ≤ 16*m ∧ coeffMass J ≤ W m β ∧
      ∀ {S : Type} [CommRing S] (x y z : S), aeval ![y,x] A = 0 →
        aeval ![y,x,z] V = 0 → aeval ![x,z] J = 0 := by
  have hA : rename (Equiv.swap 0 1) A ≠ 0 :=
    fun h => ha ((rename_eq_zero_iff_of_injective _ (Equiv.swap 0 1).injective).mp h)
  have hV' : ∀ {S : Type} [CommRing S] [Nontrivial S] (x y : S),
      aeval ![Polynomial.C x,Polynomial.C y,Polynomial.X] (rename (Equiv.swap 0 1) V) ≠ 0 := by
    intro S _ _ x y
    rw [aeval_rename,show ![Polynomial.C x,Polynomial.C y,Polynomial.X] ∘
      (Equiv.swap 0 1 : Fin 3 ≃ Fin 3) = ![Polynomial.C y,Polynomial.C x,Polynomial.X] by
        funext i
        fin_cases i <;> simp [Equiv.swap_apply_def]]
    exact hV y x
  obtain ⟨J,hn,hd,hb,hz⟩ := project_eliminant_budget _ _ m β hβ hA hV'
    ((totalDegree_rename_le ..).trans da) ((totalDegree_rename_le ..).trans dv)
    ((coeffMass_rename_le ..).trans ca) ((coeffMass_rename_le ..).trans cv)
  refine ⟨J,hn,hd,hb,?_⟩
  intro S _ x y z he hf
  exact hz x y z ((swapA_eval A x y).trans he) ((swapV_eval V x y z).trans hf)

#print axioms project_eliminant_budget
#print axioms project_eliminant_budget_swap
end
end Buchi.S2
