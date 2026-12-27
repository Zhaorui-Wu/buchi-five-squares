import ParamScaleSupport

/-! §3 from the projective polynomial estimates of Poulakis. Instead
of factoring an implicit resultant, bound the coefficient ratios directly
by minors of the cleared substitution matrix. This does not require the
height of either scale or of any of the final three coordinates. -/

open Buchi.S4 Buchi.S4.Window MvPolynomial AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S3.Param
noncomputable section
local notation "KA" => AlgebraicNumbers

variable {W U V F : Binary} {X Z : ℤ} {l : ℝ} {x y : ℚ} {A : Fractions}

def NoRationalInfinity (F : Binary) : Prop :=
  ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → eval ![a,b] (homogeneousComponent F.totalDegree F) ≠ 0

theorem parameterHeights
    (hl : 1 ≤ l) (hi : Irreducible (overKA F)) (hn : F.totalDegree ≤ B)
    (hc : coeffLogSup F ≤ l) (hinf : NoRationalInfinity F)
    (he : eval ![X,Z] F = 0) (hz : Z ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hp : RawBound l A)
    {E : Type} [Field E] [Algebra KA E] [submoduleInProof_4 KA E]
    {t : E} {v : Fin 2 → E} (hg : Graph A F x y t v)
    (h : Cleared A x y W U V)
    {a : ℕ} (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a) :
    coeffLogSup W ≤ (B:ℝ)^47*l ∧ coeffLogSup U ≤ (B:ℝ)^47*l ∧
    coeffLogSup V ≤ (B:ℝ)^47*l := by
  obtain ⟨i,j,k,h₁,h₂,h₃,hijk⟩ := independentSupport rfl hinf he hz
  exact clearedBounds hl hx hy hp h hW hU hV
    (recoverScales hx hy hl hi (overDegree F) hn hc hp hg h₁ h₂ h₃ hijk)

theorem scaleWindow (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    {H : ℕ} {r s : ℤ}
    (hi : Irreducible (overKA F)) (hn : F.totalDegree ≤ B)
    (hc : coeffLogSup F ≤ L (Real.log H)) (hinf : NoRationalInfinity F)
    (he : eval ![X,Z] F = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hp : RawBound (L (Real.log H)) A)
    {v : Fin 2 → RatFunc KA} (hg : Graph A F x y RatFunc.X v)
    (h : Cleared A x y W U V)
    (hW : W.IsHomogeneous F.totalDegree) (hU : U.IsHomogeneous F.totalDegree)
    (hV : V.IsHomogeneous F.totalDegree) (hb : SeparatedOrbit W U V)
    (hrs : IsCoprime r s) (h0 : eval ![r,s] W ≠ 0)
    (hX : X * eval ![r,s] W = eval ![r,s] U)
    (hZ : Z * eval ![r,s] W = eval ![r,s] V)
    (hH : (H:ℤ) ≤ Z) : H < tower 216 := by
  by_cases hpos : 0 < H
  swap
  · have hzero : H = 0 := by omega
    rw [hzero]
    exact tower_pos _
  have hz : Z ≠ 0 := ne_of_gt ((show (0:ℤ) < H by exact_mod_cast hpos).trans_le hH)
  letI : submoduleInProof_4 KA (RatFunc KA) := by
    refine ⟨RatFunc.X, RatFunc.transcendental_X, ?_⟩
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective
      (Algebra.linearMap (⊤ : IntermediateField KA (RatFunc KA)) (RatFunc KA))
      (fun z => ⟨⟨z, by trivial⟩, rfl⟩)
  obtain ⟨cw,cu,cv⟩ := parameterHeights (lambda_one (Real.log_natCast_nonneg H))
    hi hn hc hinf he hz hx hy hp hg h hW hU hV
  have hd : 0 < F.totalDegree := by
    by_contra! h'
    have ht := totalDegree_eq_zero_iff_eq_C.mp (show F.totalDegree = 0 by omega)
    rw [ht, eval_C] at he
    apply hi.ne_zero
    unfold overKA
    rw [ht, he, map_zero, map_zero]
  exact singleOrbitWindow abc mit hd hn hW hU hV hb cw cu cv hrs h0 hX hZ hH

#print axioms parameterHeights
#print axioms scaleWindow
end
end Buchi.S3.Param
