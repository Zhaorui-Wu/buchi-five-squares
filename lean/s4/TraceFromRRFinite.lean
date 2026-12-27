import TraceFromRRArch

open NumberField Module
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {E K I : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [Finite I]

/-- Transfer of the finite product, via the norm of the coordinate ideal. -/
theorem finiteTransfer (x : I → 𝓞 E) (hx : x ≠ 0) :
    (∏ᶠ p : FinitePlace K, ⨆ i, p (algebraMap E K (x i : E))) =
      (∏ᶠ p : FinitePlace E, ⨆ i, p (x i : E)) ^ finrank E K := by
  let ι := algebraMap (𝓞 E) (𝓞 K)
  let y := ι ∘ x
  have hy : y ≠ 0 := by
    intro he
    apply hx
    funext i
    apply FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 K)
    rw [Pi.zero_apply,map_zero]
    exact congrFun he i
  have hs : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map ι := by
    rw [Ideal.map_span,← Set.range_comp]
  have hN : (Ideal.span (Set.range y)).absNorm =
      (Ideal.span (Set.range x)).absNorm ^ finrank E K := by
    rw [hs,show ι = algebraMap (𝓞 E) (𝓞 K) from rfl,Ideal.absNorm_algebraMap,
      ← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 K) K]
  have h₁ := absNorm_mul_finprod_finitePlace_eq_one hy
  have h₂ := congrArg (fun a : ℝ => a ^ finrank E K) (absNorm_mul_finprod_finitePlace_eq_one hx)
  have he (i) : (y i : K) = algebraMap E K (x i : E) := rfl
  simp only [hN,Nat.cast_pow,he] at h₁
  simp only [mul_pow,one_pow] at h₂
  exact mul_left_cancel₀ (left_ne_zero_of_mul (h₁.trans_ne one_ne_zero)) (h₁.trans h₂.symm)

#print axioms finiteTransfer
end Buchi.S4.Window.NF.RR
