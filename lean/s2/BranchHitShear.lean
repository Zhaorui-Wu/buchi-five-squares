import BranchRoot
import ProjectionDegree

/-! If a direction is a zero of the leading form then the projection
parallel to that direction has degree strictly below the plane degree. -/

open MvPolynomial Module IntermediateField Buchi.S4
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

theorem top_slope_scaled (F : Plane) (u v : AA) (hu : u ≠ 0) :
    aeval ![u,v] (BoundaryFactors.top F) =
      u ^ F.totalDegree * (topSlope (map (algebraMap ℤ AA) F)).eval (v / u) := by
  have hinj : Function.Injective (algebraMap ℤ AA) := by
    intro x y h
    simpa using h
  have hd : (map (algebraMap ℤ AA) F).totalDegree = F.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective _ hinj]
  rw [BoundaryFactors.top, homogeneousComponent_apply, aeval_sum, Finset.sum_filter,
    topSlope,hd,support_map_of_injective _ hinj,Polynomial.eval_finsetSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hm : d.degree = d 0 + d 1 := by
    change d.sum (fun _ n => n) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  rw [hm]
  by_cases he : F.totalDegree = d 0 + d 1
  · rw [ite_eq_left he.symm,ite_eq_left he,he,pow_add,aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,coeff_map,
      Polynomial.eval_mul, Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,div_pow]
    field_simp
    rfl
  · rw [ite_eq_right (Ne.symm he),ite_eq_right he,Polynomial.eval_zero,mul_zero]

variable {D : Type} [Field D] [Algebra AA D] {x y : D}
    {F : Plane} {u v : AA}

/-- Equality with the plane degree forces a nonzero leading form. -/
theorem full_direction (hi : Irreducible (map (algebraMap ℤ AA) F))
    (hr : aeval ![x,y] (map (algebraMap ℤ AA) F) = 0)
    (hg : AA⟮x,y⟯ = ⊤)
    (hu : u ≠ 0)
    (ht : Transcendental AA (y - algebraMap AA D (v / u) * x))
    (hd : finrank AA⟮y - algebraMap AA D (v / u) * x⟯ D = F.totalDegree) :
    aeval ![u,v] (BoundaryFactors.top F) ≠ 0 := by
  let p := map (algebraMap ℤ AA) F
  let c := v / u
  have hd' : p.totalDegree = F.totalDegree := by
    have hinj : Function.Injective (algebraMap ℤ AA) := by intro a b h; simpa using h
    unfold p totalDegree
    rw [support_map_of_injective _ hinj]
  have hn := (shearIrreducible hi c).ne_zero
  have h := projectionRankLe ht hn (shearRoot hr c) (shearGeneration hg c)
  have he : (shear c p).natDegree = p.totalDegree :=
    (shear_degree p c).antisymm (hd'.le.trans (hd.ge.trans h))
  have hc := Polynomial.leadingCoeff_ne_zero.mpr hn
  change (shear c p).coeff (shear c p).natDegree ≠ 0 at hc
  rw [he,shear_top] at hc
  rw [top_slope_scaled F u v hu]
  exact mul_ne_zero (pow_ne_zero _ hu) (fun h => hc (by rw [show (topSlope p).eval c = 0 from h,map_zero]))

#print axioms full_direction
end
end Buchi.S2
