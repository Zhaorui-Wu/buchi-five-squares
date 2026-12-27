import RootConstant
import GermBasisCubicArch

open Module NumberField IntermediateField PowerSeries
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} {r w : PS} {l : ℝ}

theorem not_wild_of_cubic [NumberField E] (x a b y : 𝓞 E)
    (hab : a*b*(a-b) ≠ 0) (hx : x*(x-a) ≠ 0) (hy : y^2 = x*(x-a)*(x-b))
    (hr : (constantCoeff r)^2 = ((↑(a*x):E):AA))
    (hw : (constantCoeff w)^2 = constantCoeff r - ((a:E):AA))
    (hl : 1 ≤ l)
    (ha : ∀ ψ : E →+* ℂ, ‖ψ (a:E)‖ ≤ Real.exp (8*((B:ℝ)^72*l)))
    (hb : ∀ ψ : E →+* ℂ, ‖ψ (b:E)‖ ≤ Real.exp (8*((B:ℝ)^72*l)))
    {S : Set E} (hs : IntermediateField.adjoin ℚ S = ⊤)
    (hh : ∀ z ∈ S, absoluteLogHeight z ≤ (B:ℝ)^75*l) : ¬ Wild E r w l := by
  obtain ⟨hn,hp⟩ := constant_nonzero x a
    (left_ne_zero_of_mul (left_ne_zero_of_mul hab)) hx hr hw
  unfold Wild
  rw [field_stages hn hp]
  rintro ⟨hf,hd,_,hbad⟩
  let T := E⟮constantCoeff r⟯
  let K := T⟮constantCoeff w⟯
  let : NumberField K := hf
  let : FiniteDimensional ℚ T :=
    FiniteDimensional.of_injective (IsScalarTower.toAlgHom ℚ T K).toLinearMap
      (IsScalarTower.toAlgHom ℚ T K).injective
  let : NumberField T := ⟨⟩
  let t : T := AdjoinSimple.gen E (constantCoeff r)
  let s : K := AdjoinSimple.gen T (constantCoeff w)
  apply hbad
  apply SmallIntegralBasis.of_cubic_arch x a b y t s hab hx hy _ _
    (adjoin_generator _ _) (adjoin_generator _ _) hl hd ha hb hs hh
  · apply T.val.injective
    rw [map_pow]
    exact hr
  · apply K.val.injective
    rw [map_pow,map_sub,map_sub]
    exact hw

#print axioms not_wild_of_cubic
end
end Buchi.S4
