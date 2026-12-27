import BoundaryRoute

/-! The same rational ideal preserves the square equations and the
nonconsecutive condition at any geometric realization. -/
namespace Buchi.S2

open MvPolynomial Buchi.S5 MordellPlaneCurves.Arithmetic.PlaneModel

local notation "AA" => AlgebraicNumbers
local notation "Poly" => MvPolynomial (Fin 5) ℚ

variable {E D : Type} [Field E] [CharZero E] [Field D] [CharZero D]
  {a : Fin 5 → E} {b : Fin 5 → D} {Y : Roots} {H : ℕ}

theorem CurveRoom.bs (c : CurveRoom a Y H) (hn : ¬ NatConsecutive Y)
    (he : ∀ F : Poly, aeval a F = 0 ↔ aeval b F = 0) :
    (∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val:D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val:D)^2) ∧
    ¬ ∃ t : D, ∀ i : Fin 5, b i^2 = (t+i.val)^2 := by
  constructor
  · intro i
    have hs : a i ^ 2 = a 0 ^ 2 + (i.val:E)*(a 1 ^ 2 - a 0 ^ 2 - 1) + (i.val:E)^2 := by
      by_cases h : 2 ≤ i.val
      · rw [c.sq i h]
        ring
      · have h' : i = 0 ∨ i = 1 := by omega
        rcases h' with rfl | rfl <;> simp
        ring
    have hp := he (X i ^ 2 - (X 0 ^ 2 + (i.val:Poly)*(X 1 ^ 2 - X 0 ^ 2 - 1) +
      (i.val:Poly)^2))
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_natCast,
      aeval_X, sub_eq_zero] at hp
    exact hp.mp hs
  · rintro ⟨t,ht⟩
    apply hn
    have h₀ : t^2 = b 0^2 := by simpa using (ht 0).symm
    obtain ⟨s,hs⟩ : ∃ s : ℤ, t = s*b 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₀ with h | h
      · exact ⟨1,by simpa using h⟩
      · exact ⟨-1,by simpa using h⟩
    refine ⟨s*(Y 0:ℤ),fun i => ?_⟩
    let F : Poly := X i ^ 2 - ((s:Poly)*X 0 + (i.val:Poly))^2
    have hb : aeval b F = 0 := by
      simpa only [F,map_sub,map_add,map_pow,map_mul,map_intCast,map_natCast,aeval_X,
        sub_eq_zero,← hs] using ht i
    have hy := c.spec F ((he F).mpr hb)
    simp only [F,map_sub,map_add,map_pow,map_mul,map_intCast,map_natCast,eval_X,
      sub_eq_zero] at hy
    exact_mod_cast hy

/-- The ideal also detects transcendence, before and after extension of constants. -/
theorem CurveRoom.branch_trans [Algebra AA D] (c : CurveRoom a Y H)
    (he : ∀ F : Poly, aeval a F = 0 ↔ aeval b F = 0) :
    ∃ i : Fin 5, Transcendental AA (b i) := by
  obtain ⟨i,hi⟩ : ∃ i, Transcendental ℤ (a i) :=
    c.nonconstant.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  have ht : Transcendental ℚ (b i) := by
    rintro ⟨p,hp,h⟩
    apply hi
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    refine ⟨p,hp,?_⟩
    have hf := he (Polynomial.aeval (X i : Poly) p)
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X] at hf
    exact hf.mpr h
  exact ⟨i,ht.extendScalars AA⟩

#print axioms CurveRoom.bs
#print axioms CurveRoom.branch_trans

end Buchi.S2
