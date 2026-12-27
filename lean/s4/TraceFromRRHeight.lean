import TraceFromRRFinite
import MordellReturn

open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {E K I : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

theorem mulHeightTransfer [Finite I] (x : I → 𝓞 E) (hx : x ≠ 0) :
    Height.mulHeight (fun i => algebraMap E K (x i : E)) =
      Height.mulHeight (fun i => (x i : E)) ^ finrank E K := by
  have h : (fun i => (x i : E)) ≠ 0 := by
    intro he
    exact hx (funext fun i => RingOfIntegers.ext (congrFun he i))
  have h' : (fun i => algebraMap E K (x i : E)) ≠ 0 := by
    intro he
    apply h
    exact funext fun i => (map_eq_zero_iff _ (algebraMap E K).injective).mp (congrFun he i)
  rw [NumberField.mulHeight_eq h',NumberField.mulHeight_eq h,
    archTransfer (fun i => (x i : E)),finiteTransfer x hx,mul_pow]

/-- Absolute logarithmic height does not depend on which number field
contains the coordinate. This removes the splitting degree from descent. -/
theorem heightTransfer (x : E) :
    absoluteLogHeight (algebraMap E K x) = absoluteLogHeight x := by
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  have hx : (![a,b] : Fin 2 → 𝓞 E) ≠ 0 :=
    fun h => (nonZeroDivisors.ne_zero hb) (congrFun h 1)
  have ht := mulHeightTransfer (K := K) _ hx
  have h₁ : (fun i => algebraMap E K ((![a,b] : Fin 2 → 𝓞 E) i : E)) =
      ![algebraMap E K (a:E),algebraMap E K (b:E)] := by funext i; fin_cases i <;> rfl
  have h₂ : (fun i => ((![a,b] : Fin 2 → 𝓞 E) i : E)) = ![(a:E),(b:E)] := by
    funext i; fin_cases i <;> rfl
  rw [h₁,h₂] at ht
  change absoluteLogHeight (algebraMap E K ((a:E) / (b:E))) =
    absoluteLogHeight ((a:E) / (b:E))
  rw [map_div₀,absoluteLogHeight,absoluteLogHeight,Height.logHeight₁_div_eq_logHeight,
    Height.logHeight₁_div_eq_logHeight,Height.logHeight_eq_log_mulHeight,
    Height.logHeight_eq_log_mulHeight,ht,Real.log_pow,← finrank_mul_finrank ℚ E K,Nat.cast_mul]
  have hd : (finrank E K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos.ne')
  rw [mul_comm (finrank ℚ E : ℝ),mul_div_mul_left _ _ hd]

#print axioms heightTransfer
end Buchi.S4.Window.NF.RR
