import ParamProject

/-! Recover the points at infinity directly from the highest homogeneous
part of a plane equation. Repeated directions and weight-zero rows are
allowed; neither the choice of parametrization nor genus enters here. -/

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S3.Param MvPolynomial
open Buchi.S2.ProjectChoice
open scoped Classical
namespace Buchi.S2.BoundaryFactors
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {ι : Type} [Fintype ι] {P : ι → FourBranch AA} {i : Fin 5} {t : ℕ}
  {F : Binary}

abbrev top (F : Binary) := homogeneousComponent F.totalDegree F

def weight (P : ι → FourBranch AA) (p : ι) : ℕ := (FourBranch.mult P p).toNat

theorem sum_weight (P : ι → FourBranch AA) :
    ((∑ p, weight P p : ℕ) : ℤ) = FourBranch.degree P := by
  simp [weight, FourBranch.degree, FourBranch.mult]

omit [Fintype ι] in
theorem hit_of_direction (hi : ∀ p, boundaryRows P p i ≠ 0)
    {x s : AA} (hx : x ≠ 0 ∨ s ≠ 0) {p : ι} (hw : weight P p ≠ 0)
    (he : FourBranch.residue P p i * s = Z t (FourBranch.residue P p) * x) :
    ∃ q c, c ≠ (0:AA) ∧ aeval ![x,s] (X 0 : Binary) = c * boundaryRows P q i ∧
      aeval ![x,s] (X 1 : Binary) = c * Z t (boundaryRows P q) := by
  let q : BoundaryIndex P := ⟨p, fun h => hw (by simp [weight,h])⟩
  have hn : FourBranch.residue P p i ≠ 0 := hi q
  have h : x ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact hx.elim (fun h' => h' hz) (fun h' => h' ((mul_eq_zero.mp he).resolve_left hn))
  refine ⟨q, x / FourBranch.residue P p i, div_ne_zero h hn, ?_, ?_⟩
  · rw [aeval_X, Matrix.cons_val_zero]
    exact (div_mul_cancel₀ x hn).symm
  · rw [aeval_X, Matrix.cons_val_one]
    change s = x / FourBranch.residue P p i * Z t (FourBranch.residue P p)
    rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm s, he, mul_comm]

theorem hits_of_eval_factors (hi : ∀ p, boundaryRows P p i ≠ 0)
    {c : AA} (hc : c ≠ 0)
    (hf : ∀ x s : AA, aeval ![x,s] (top F) = c * ∏ p,
      (FourBranch.residue P p i * s - Z t (FourBranch.residue P p) * x) ^ weight P p) :
    HitsProjection (top F) (X 0) (X 1) (boundaryRows P) i t := by
  intro x s hx hz
  rw [hf] at hz
  obtain ⟨p,_,hp⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hc)
  have hw : weight P p ≠ 0 := by intro h; simp [h] at hp
  exact hit_of_direction hi hx hw (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp))

/-- The product is indexed by all branches, not just distinct rows. -/
theorem hits_of_factors (hi : ∀ p, boundaryRows P p i ≠ 0)
    {c : AA} (hc : c ≠ 0)
    (hf : MvPolynomial.map (algebraMap ℤ AA) (top F) = C c * ∏ p,
      (C (FourBranch.residue P p i) * X 1 -
        C (Z t (FourBranch.residue P p)) * X 0) ^ weight P p) :
    HitsProjection (top F) (X 0) (X 1) (boundaryRows P) i t := by
  apply hits_of_eval_factors hi hc
  intro x s
  have h := congrArg (eval ![x,s]) hf
  simpa [eval_map, aeval_eq_eval₂Hom] using h

#print axioms hits_of_factors
end
end Buchi.S2.BoundaryFactors
