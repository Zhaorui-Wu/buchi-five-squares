import GermBasisParity
import GermBasisNorm

/-! TwoRadicals §§1,4: the physical cubic and its actual two selected
roots give both small-basis steps. The ordinate may even vanish when
the abscissa is the third root. No height of x, y, t, or u is used. -/

open NumberField Module IntermediateField Buchi.S4.Window
open MordellPlaneCurves.AbcStatement
namespace Buchi.S4
noncomputable section
variable {A E K : Type} [Field A] [NumberField A] [Field E] [NumberField E]
  [Field K] [NumberField K] [Algebra A E] [Algebra E K]

theorem EvenQuadraticStep.of_cubic (x a b y : 𝓞 A) (t : E) (u : K)
    (hab : a*b*(a-b) ≠ 0) (hx : x*(x-a) ≠ 0) (hy : y^2 = x*(x-a)*(x-b))
    (ht : t^2 = algebraMap A E ((a*x:𝓞 A):A))
    (hu : u^2 = algebraMap E K (t - algebraMap A E (a:A)))
    (hE : IntermediateField.adjoin A {t} = ⊤) (hK : IntermediateField.adjoin E {u} = ⊤)
    {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (ha : absoluteLogHeight (a:A) ≤ (B:ℝ)^68*l)
    (hb : absoluteLogHeight (b:A) ≤ (B:ℝ)^68*l) :
    EvenQuadraticStep A E ((B:ℝ)^74*l) ∧ EvenQuadraticStep E K ((B:ℝ)^74*l) := by
  have hdE := (LinearMap.finrank_le_finrank_of_injective
    (f := (IsScalarTower.toAlgHom ℚ E K).toLinearMap) (IsScalarTower.toAlgHom ℚ E K).injective).trans hd
  have hdA := (LinearMap.finrank_le_finrank_of_injective
    (f := (IsScalarTower.toAlgHom ℚ A E).toLinearMap) (IsScalarTower.toAlgHom ℚ A E).injective).trans hdE
  have ha' := translated_house (a:A) hl hdA ha
  have hb' := translated_house (b:A) hl hdA hb
  have hD : 2*a*b*(a-b) ≠ 0 := by
    rw [mul_assoc 2 a b,mul_assoc]
    exact mul_ne_zero two_ne_zero hab
  have ha₀ := left_ne_zero_of_mul (left_ne_zero_of_mul hab)
  constructor
  · exact ⟨a*x,Ideal.span {2*a*b*(a-b)},t,mul_ne_zero ha₀ (left_ne_zero_of_mul hx),
      mt Ideal.span_singleton_eq_bot.mp hD,first_radical_even_away x a b y hx hy,
      cubic_bad_norm a b hD hl hdA ha' hb',ht,hE⟩
  let f := algebraMap (𝓞 A) (𝓞 E)
  have hf {z : 𝓞 A} (hz : z ≠ 0) : f z ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mp
      ((map_ne_zero (algebraMap A E)).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hz))
  have ht' : IsIntegral ℤ t := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [ht]
    exact (a*x).isIntegral_coe.map (IsScalarTower.toAlgHom ℚ A E)
  let T : 𝓞 E := ⟨t,ht'⟩
  have htE : T^2 = f a * f x := by
    rw [← map_mul]
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact ht
  have hxE := hf hx
  have hyE := congrArg f hy
  have hDE := hf hD
  simp only [map_mul,map_sub,map_pow,map_ofNat] at hxE hyE hDE
  have ht₀ : T - f a ≠ 0 := by
    have hz : (T-f a)*(T+f a) = f a*(f x-f a) := by linear_combination htE
    exact left_ne_zero_of_mul (hz ▸ mul_ne_zero (hf ha₀) (right_ne_zero_of_mul hxE))
  refine ⟨T - f a,Ideal.span {2*f a*f b*(f a-f b)},u,ht₀,mt Ideal.span_singleton_eq_bot.mp hDE,
    second_radical_even_away _ _ _ _ T hxE hyE htE,?_,?_,hK⟩
  · exact cubic_bad_norm _ _ hDE hl hdE (fun ψ => ha' (ψ.comp (algebraMap A E)))
      (fun ψ => hb' (ψ.comp (algebraMap A E)))
  · change u^2 = algebraMap E K (algebraMap (𝓞 E) E (T-f a))
    rw [map_sub]
    exact hu

theorem SmallIntegralBasis.of_cubic (x a b y : 𝓞 A) (t : E) (u : K)
    (hab : a*b*(a-b) ≠ 0) (hx : x*(x-a) ≠ 0) (hy : y^2 = x*(x-a)*(x-b))
    (ht : t^2 = algebraMap A E ((a*x:𝓞 A):A))
    (hu : u^2 = algebraMap E K (t - algebraMap A E (a:A)))
    (hE : IntermediateField.adjoin A {t} = ⊤) (hK : IntermediateField.adjoin E {u} = ⊤)
    {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (ha : absoluteLogHeight (a:A) ≤ (B:ℝ)^68*l)
    (hb : absoluteLogHeight (b:A) ≤ (B:ℝ)^68*l)
    {S : Set A} (hs : IntermediateField.adjoin ℚ S = ⊤)
    (hh : ∀ z ∈ S, absoluteLogHeight z ≤ (B:ℝ)^75*l) :
    SmallIntegralBasis K ((B:ℝ)^82*l) := by
  obtain ⟨h₁,h₂⟩ := EvenQuadraticStep.of_cubic x a b y t u hab hx hy ht hu hE hK hl hd ha hb
  exact two_steps hs hl hd hh h₁ h₂

#print axioms EvenQuadraticStep.of_cubic
#print axioms SmallIntegralBasis.of_cubic
end
end Buchi.S4
