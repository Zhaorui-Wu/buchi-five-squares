import JetConstant

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {E : IntermediateField ℚ AA} [Algebra E K] {p : Fin n → Polynomial E} {b : Row K}

def Row.cost (b : Row K) (p : Fin n → Polynomial E) : ℝ :=
  (3*(n:ℝ)-1)*localPlaneHeight p b.origin +
    3*n*Real.log ((localDegree p b.origin:ℝ)*n) + 7*b.e*n

theorem Row.cost_nonneg (b : Row K) (p : Fin n → Polynomial E) (hn : 0 < n) :
    0 ≤ b.cost p := by
  have h := effectiveTuple
    (fun i : Fin n × Fin (B+1) => (localPlane p b.origin i.1).coeff i.2.val)
  have hp : 0 ≤ localPlaneHeight p b.origin :=
    le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg i)
      (Real.log_nonneg (h.one i))) (h.mass ∅)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ Real.log ((localDegree p b.origin:ℝ)*n) := by
    by_cases hd : localDegree p b.origin = 0
    · simp [hd]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)) hn')
  have h₀ : 0 ≤ 3*(n:ℝ)-1 := by linarith
  unfold cost
  exact add_nonneg (add_nonneg (mul_nonneg h₀ hp) (by positivity)) (by positivity)

theorem Row.LocalEquation.flat (h : b.LocalEquation p) (hn : 0 < n) (he : 0 < b.e)
    (hz : ∀ i, 0 < i → i ≤ b.order → PowerSeries.coeff i b.ordinate = 0) :
    b.Puiseux p := by
  obtain ⟨u,hu,hc⟩ := h.constant he
  have hw : Effective (fun _ : Place K => (1:ℝ)) (b.cost p) :=
    ⟨fun _ => le_rfl,fun _ => by simpa using b.cost_nonneg p hn⟩
  refine ⟨0,u,fun _ => 1,hu,hw,by simp,?_⟩
  intro a i _ hi
  rw [Real.one_rpow,mul_one]
  by_cases hi' : i = 0
  · subst i; exact hc a
  rw [hz i (Nat.pos_of_ne_zero hi') hi,map_zero]
  exact zero_le_one.trans (hu.one a)

#print axioms Row.LocalEquation.flat
end Buchi.S4.Window.NF.RR
