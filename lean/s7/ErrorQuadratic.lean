import FirstNullSolve
open MvPolynomial
namespace Buchi.S7
variable {ι κ : Type} (d : MarkData ι κ) {ρ : κ → MvPolynomial ι ℤ}
    {x y : ι} {r : Fin 5 → ι}

theorem MarkData.quadratic (h : d.Valid ρ x y r) :
    (ρ d.lam).totalDegree ≤ 2 ∧ (ρ d.theta).totalDegree ≤ 2 := by
  rw [h.2.1,h.2.2,sqRelation,mark]
  have h0 : ((d.i.val : MvPolynomial ι ℤ)).totalDegree = 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ),totalDegree_C]
  constructor
  · refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_pow _ _).trans (by simp [h0])))
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp [h0])

#print axioms MarkData.quadratic
end Buchi.S7
