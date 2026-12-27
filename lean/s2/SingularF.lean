import Mathlib

open Polynomial
namespace Buchi.S2
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℤ

/-- The first variable is the outer polynomial variable x. -/
def singularEquiv : R ≃+* ℤ[X][X] :=
  (MvPolynomial.finSuccEquiv ℤ 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv)

def singularF (F : R) : ℤ[X][X] := singularEquiv F

theorem singularF_map (F : R) :
    singularF F = (MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingHom := rfl

theorem singularF_natDegree (F : R) : (singularF F).natDegree = F.degreeOf 0 := by
  rw [singularF_map,natDegree_map_eq_of_injective
    (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).injective,MvPolynomial.natDegree_finSuccEquiv]

theorem singularF_degree (F : R) : (singularF F).natDegree ≤ F.totalDegree := by
  rw [singularF_natDegree]
  exact MvPolynomial.degreeOf_le_totalDegree _ _

theorem singularF_X_zero : singularF (MvPolynomial.X 0) = X := by
  rw [singularF_map,MvPolynomial.finSuccEquiv_X_zero,map_X]

theorem singularF_X_one : singularF (MvPolynomial.X 1) = C X := by
  erw [singularF_map,MvPolynomial.finSuccEquiv_X_succ (j := (0:Fin 1)),map_C]
  simp

theorem singularF_eval (F : R) (x y : ℤ) :
    eval₂ (evalRingHom y) x (singularF F) = MvPolynomial.eval ![x,y] F := by
  have h : (eval₂RingHom (evalRingHom y) x).comp singularEquiv.toRingHom =
      MvPolynomial.eval ![x,y] := by
    ext i : 1
    · exact Subsingleton.elim _ _
    · change eval₂ (evalRingHom y) x (singularF (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval_X]
      fin_cases i
      · change eval₂ (evalRingHom y) x (singularF (MvPolynomial.X 0)) = x
        rw [singularF_X_zero,eval₂_X]
      · change eval₂ (evalRingHom y) x (singularF (MvPolynomial.X 1)) = y
        rw [singularF_X_one,eval₂_C]
        exact eval_X
  exact DFunLike.congr_fun h F

#print axioms singularF_eval
#print axioms singularF_degree
end
end Buchi.S2
