import ParamScaleBudget
import ParamScaleKernel

open Polynomial Height Buchi.S4 Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel AlgebraicFunctionFields.V
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {F W U V : Binary} {x y : ℚ} {A : Fractions} {l : ℝ} {a n : ℕ}
  {E : Type} [Field E] [Algebra KA E] [submoduleInProof_4 KA E]
  {t : E} {v : Fin 2 → E}

theorem recoverScales (hx : x ≠ 0) (hy : y ≠ 0) (hl : 1 ≤ l)
    (hi : Irreducible (overKA F)) (hd : (overKA F).totalDegree = n) (hn : n ≤ B)
    (hc : coeffLogSup F ≤ l) (hp : RawBound l A) (hg : Graph A F x y t v)
    {i j k : SampleIndex n}
    (h₁ : F.coeff i.val ≠ 0) (h₂ : F.coeff j.val ≠ 0) (h₃ : F.coeff k.val ≠ 0)
    (h : independent i j k) :
    logHeight₁ x ≤ (B:ℝ)^45*l ∧ logHeight₁ y ≤ (B:ℝ)^45*l := by
  apply scales hx hy hn hl hc h₁ h₂ h₃ h
  exact kernelRatio hl hn _ (smallMat hl hp hn) _ (kernelLine hx hy hi hd hg)
    k (scaled_ne hx hy h₃)

private theorem parts {M : ℝ} (h : logHeight₁ x ≤ M) :
    |(x.num:ℝ)| ≤ Real.exp M ∧ |((x.den:ℤ):ℝ)| ≤ Real.exp M := by
  have hd : 0 < x.den := x.den_pos
  rw [Rat.logHeight₁_eq_log_max, Real.log_le_iff_le_exp (by positivity), Nat.cast_max] at h
  have he : (x.num.natAbs:ℝ) = |(x.num:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [he, max_le_iff] at h
  simpa using h

private theorem finalBudget (hl : 1 ≤ l) :
    ((polyD + polyD : ℕ):ℝ) + (((B:ℝ)^45*l+(B:ℝ)^45*l) +
      ((B:ℝ)^37*l+(B:ℝ)^37*l)) ≤ (B:ℝ)^47*l := by
  have h : ((polyD+polyD:ℕ):ℝ) + (((B:ℝ)^45+B^45) +
      ((B:ℝ)^37+B^37)) ≤ (B:ℝ)^47 := by
    exact_mod_cast (show polyD+polyD+(B^45+B^45+(B^37+B^37)) ≤ B^47 by decide)
  have ht := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ l)
  simp only [add_mul] at ht
  push_cast at *
  linarith only [ht, le_mul_of_one_le_right (by positivity : 0 ≤ (polyD:ℝ)) hl]

private theorem cleared_one {P Q : ℤ[X]} {c d : ℤ}
    (hl : 1 ≤ l) (hp : PoulakisFactor l P) (hq : PoulakisFactor l Q)
    (hW : W.IsHomogeneous a)
    (hc : |(c:ℝ)| ≤ Real.exp ((B:ℝ)^45*l)) (hd : |(d:ℝ)| ≤ Real.exp ((B:ℝ)^45*l))
    (hc' : c ≠ 0) (hd' : d ≠ 0)
    (hw : affine W ∣ C c * C d * (P*Q)) :
    coeffLogSup W ≤ (B:ℝ)^47*l := by
  have ht := ((controlledConst hc).mul (controlledConst hd)).mul
    ((hp.cost hl).mul (hq.cost hl))
  rw [zero_add, zero_add] at ht
  have hP : P ≠ 0 := by obtain ⟨_,hn,_,hp,_⟩ := hp; exact ne_zero_of_dvd_ne_zero hn hp
  have hQ : Q ≠ 0 := by obtain ⟨_,hn,_,hq,_⟩ := hq; exact ne_zero_of_dvd_ne_zero hn hq
  have hb := ht.factor (by simp [hc',hd',hP,hQ]) hw
  have h := logSup_le (fun i => (hb.coeff i).trans (Real.exp_le_exp.mpr (finalBudget hl)))
    (by positivity) a
  rwa [back hW] at h

/-- These three divisibilities suffice; no height or degree bound on
the canceled common factor (including content) is needed. -/
structure Cleared (A : Fractions) (x y : ℚ) (W U V : Binary) : Prop where
  w : affine W ∣ C (x.den:ℤ) * C (y.den:ℤ) * (A.q * A.s)
  u : affine U ∣ C x.num * C (y.den:ℤ) * (A.p * A.s)
  v : affine V ∣ C (x.den:ℤ) * C y.num * (A.q * A.r)

theorem clearedBounds (hl : 1 ≤ l) (hx : x ≠ 0) (hy : y ≠ 0)
    (hA : RawBound l A) (h : Cleared A x y W U V)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a)
    (hxy : logHeight₁ x ≤ (B:ℝ)^45*l ∧ logHeight₁ y ≤ (B:ℝ)^45*l) :
    coeffLogSup W ≤ (B:ℝ)^47*l ∧ coeffLogSup U ≤ (B:ℝ)^47*l ∧
    coeffLogSup V ≤ (B:ℝ)^47*l := by
  obtain ⟨hx₁,hx₂⟩ := parts hxy.1
  obtain ⟨hy₁,hy₂⟩ := parts hxy.2
  have hx' : (x.den:ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy' : (y.den:ℤ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  exact ⟨cleared_one hl hA.q hA.s hW hx₂ hy₂ hx' hy' h.w,
    cleared_one hl hA.p hA.s hU hx₁ hy₂ (by simpa using hx) hy' h.u,
    cleared_one hl hA.q hA.r hV hx₂ hy₁ hx' (by simpa using hy) h.v⟩

#print axioms recoverScales
#print axioms clearedBounds
end Buchi.S3.Param
