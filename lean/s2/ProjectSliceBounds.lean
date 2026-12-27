import ProjectSlice

open MvPolynomial
namespace Buchi.S2
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 3) ℤ

/-- A relabelling cannot increase the coefficient mass, even if some
monomials collide. This also covers the optional interchange of X and Y. -/
theorem coeffMass_rename_le {σ τ : Type} [DecidableEq τ]
    (f : σ → τ) (P : MvPolynomial σ ℤ) : coeffMass (rename f P) ≤ coeffMass P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine (coeffMass_sum ..).trans ?_
  simp only [rename_monomial,coeffMass_monomial]
  exact le_rfl

private def relabelA : Fin 2 → Fin 3 := ![1,0]
private def relabelV : Fin 3 → Fin 3 := ![1,0,2]

private theorem sliceA_fin (A : R) :
    sliceA A = finSuccEquiv ℤ 2 (rename relabelA A) := by
  have he : (aeval ![Polynomial.C (X 0),Polynomial.X] : R →ₐ[ℤ] Polynomial R) =
      (finSuccEquiv ℤ 2).toAlgHom.comp (rename relabelA) := by
    apply algHom_ext
    intro i
    rw [aeval_X,AlgHom.comp_apply,rename_X]
    fin_cases i
    · exact (finSuccEquiv_X_succ (j := (0:Fin 2))).symm
    · exact finSuccEquiv_X_zero.symm
  rw [sliceA,he]
  rfl

private theorem sliceV_fin (V : T) :
    sliceV V = finSuccEquiv ℤ 2 (rename relabelV V) := by
  have he : (aeval ![Polynomial.C (X 0),Polynomial.X,Polynomial.C (X 1)] :
      T →ₐ[ℤ] Polynomial R) = (finSuccEquiv ℤ 2).toAlgHom.comp (rename relabelV) := by
    apply algHom_ext
    intro i
    rw [aeval_X,AlgHom.comp_apply,rename_X]
    fin_cases i
    · exact (finSuccEquiv_X_succ (j := (0:Fin 2))).symm
    · exact finSuccEquiv_X_zero.symm
    · exact (finSuccEquiv_X_succ (j := (1:Fin 2))).symm
  rw [sliceV,he]
  rfl

theorem sliceA_ne_zero {A : R} (ha : A ≠ 0) : sliceA A ≠ 0 := by
  have hi : Function.Injective relabelA := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  rw [sliceA_fin]
  intro h
  exact ha ((rename_eq_zero_iff_of_injective _ hi).mp
    ((finSuccEquiv ℤ 2).injective (h.trans (map_zero _).symm)))

private theorem cutMass (P : T) (i : ℕ) :
    coeffMass ((finSuccEquiv ℤ 2 P).coeff i) ≤ coeffMass P := by
  let s := ((finSuccEquiv ℤ 2 P).coeff i).support
  refine le_trans ?_ (coeffMass_on P (s.image (Finsupp.cons i)))
  rw [Finset.sum_image]
  · simp only [coeffMass,finSuccEquiv_coeff_coeff,s,le_refl]
  · exact fun _ _ _ _ he => (Finsupp.cons_injective2 he).2

private theorem cutDegree (P : T) (i : ℕ) :
    ((finSuccEquiv ℤ 2 P).coeff i).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv ℤ 2 P).coeff i = 0
  · simp [h]
  exact (Nat.le_add_right _ i).trans (totalDegree_coeff_finSuccEquiv_add_le P i h)

theorem sliceA_natDegree (A : R) : (sliceA A).natDegree ≤ A.totalDegree := by
  rw [sliceA_fin,natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree ..).trans (totalDegree_rename_le ..)

theorem sliceV_natDegree (V : T) : (sliceV V).natDegree ≤ V.totalDegree := by
  rw [sliceV_fin,natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree ..).trans (totalDegree_rename_le ..)

theorem sliceA_degree (A : R) (i : ℕ) : ((sliceA A).coeff i).totalDegree ≤ A.totalDegree := by
  rw [sliceA_fin]
  exact (cutDegree _ i).trans (totalDegree_rename_le ..)

theorem sliceV_degree (V : T) (i : ℕ) : ((sliceV V).coeff i).totalDegree ≤ V.totalDegree := by
  rw [sliceV_fin]
  exact (cutDegree _ i).trans (totalDegree_rename_le ..)

theorem sliceA_mass (A : R) (i : ℕ) : coeffMass ((sliceA A).coeff i) ≤ coeffMass A := by
  rw [sliceA_fin]
  exact (cutMass _ i).trans (coeffMass_rename_le ..)

theorem sliceV_mass (V : T) (i : ℕ) : coeffMass ((sliceV V).coeff i) ≤ coeffMass V := by
  rw [sliceV_fin]
  exact (cutMass _ i).trans (coeffMass_rename_le ..)

#print axioms sliceA_ne_zero
#print axioms sliceV_mass
end
end Buchi.S2
