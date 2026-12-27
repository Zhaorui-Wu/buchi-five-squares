import JetEquation

open Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] {E : IntermediateField ℚ AA} [Algebra E K] {n : ℕ}

/-- The local plane equation in the formal parameter, before substituting the ordinate. -/
def equation (p : Fin n → Polynomial E) (b : Row K) : K[X][X] :=
  (X : K[X][X])^n + ∑ i : Fin n, Polynomial.C (expand K b.e (localPlane p b.origin i)) * X^i.val

theorem equation_monic (p : Fin n → Polynomial E) (b : Row K) :
    (equation p b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt fun i => expand K b.e (localPlane p b.origin i))

theorem equation_degree (p : Fin n → Polynomial E) (b : Row K) :
    (equation p b).natDegree = n := by
  let a := fun i => expand K b.e (localPlane p b.origin i)
  apply natDegree_eq_of_degree_eq_some
  exact (degree_add_eq_left_of_degree_lt ((degree_sum_fin_lt a).trans_eq
    (degree_X_pow n).symm)).trans (degree_X_pow n)

end
end Buchi.S4.Window.NF.RR.JD
