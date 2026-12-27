import ProjectSliceBounds
import ProjectDet

open MvPolynomial
namespace Buchi.S2
noncomputable section
local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 3) ℤ
local notation "J" => fun (A : R) (V : T) =>
  Polynomial.resultant (sliceA A) (sliceV V) (Polynomial.natDegree (sliceA A)) 8

/-- Use the actual degree in y of A, and the fixed degree ceiling of V. -/
theorem slice_resultant_eight (A : R) (V : T) (m : ℕ) (A₀ V₀ : ℝ)
    (ha : 1 ≤ A₀) (hv : 1 ≤ V₀) (da : A.totalDegree ≤ m) (dv : V.totalDegree ≤ 8)
    (ca : coeffMass A ≤ A₀) (cv : coeffMass V ≤ V₀) :
    (J A V).totalDegree ≤ 16*m ∧
    coeffMass (J A V) ≤ ((m+8).factorial : ℝ)*A₀^8*V₀^m :=
  project_det_eight _ _ m A₀ V₀ ha hv ((sliceA_natDegree A).trans da)
    (fun i => (sliceA_degree A i).trans da) (fun i => (sliceV_degree V i).trans dv)
    (fun i => (sliceA_mass A i).trans ca) (fun i => (sliceV_mass V i).trans cv)

local notation "swap" => Equiv.swap 0 1

/-- When y is the first root, both input polynomials must be exchanged;
in particular the coefficient t of the second root is exchanged too. -/
theorem slice_resultant_swap (A : R) (V : T) (m : ℕ) (A₀ V₀ : ℝ)
    (ha : 1 ≤ A₀) (hv : 1 ≤ V₀) (da : A.totalDegree ≤ m) (dv : V.totalDegree ≤ 8)
    (ca : coeffMass A ≤ A₀) (cv : coeffMass V ≤ V₀) :
    (J (rename swap A) (rename swap V)).totalDegree ≤ 16*m ∧
    coeffMass (J (rename swap A) (rename swap V)) ≤ ((m+8).factorial : ℝ)*A₀^8*V₀^m :=
  slice_resultant_eight _ _ _ _ _ ha hv
    ((totalDegree_rename_le ..).trans da) ((totalDegree_rename_le ..).trans dv)
    ((coeffMass_rename_le ..).trans ca) ((coeffMass_rename_le ..).trans cv)

section
variable {E : Type*} [CommRing E]

theorem swapA_eval (A : R) (x y : E) :
    aeval ![x,y] (rename swap A) = aeval ![y,x] A := by
  rw [aeval_rename,show ![x,y] ∘ (swap : Fin 2 ≃ Fin 2) = ![y,x] by
    funext i
    fin_cases i <;> simp]

theorem swapV_eval (V : T) (x y z : E) :
    aeval ![x,y,z] (rename swap V) = aeval ![y,x,z] V := by
  rw [aeval_rename,show ![x,y,z] ∘ (swap : Fin 3 ≃ Fin 3) = ![y,x,z] by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]]

end

#print axioms slice_resultant_eight
#print axioms slice_resultant_swap
#print axioms swapV_eval
end
end Buchi.S2
