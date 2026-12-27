import PhysicalScaleField

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open PowerSeries NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}
structure SplitData (E : IntermediateField ℚ AA) [NumberField E]
    (m : Mark AA D) (l : ℝ) where
  a : 𝓞 E
  b : 𝓞 E
  ca : ((a:E):AA) = m.a
  cb : ((b:E):AA) = m.b
  ha : ∀ ψ : E →+* ℂ, ‖ψ (a:E)‖ ≤ Real.exp (2*((B:ℝ)^72*l))
  hb : ∀ ψ : E →+* ℂ, ‖ψ (b:E)‖ ≤ Real.exp (2*((B:ℝ)^72*l))
  gen : Set E
  spans : IntermediateField.adjoin ℚ gen = ⊤
  height : ∀ z ∈ gen, absoluteLogHeight z ≤ (B:ℝ)^75*l

def SplitData.scale (h : SplitData E m l) (d : ℕ) (hd : 0 < d)
    (hu : (d:ℝ) ≤ Real.exp (3*((B:ℝ)^72*l))) :
    SmallSplit E (m.scale d hd) l where
  a := (d:𝓞 E)^2*h.a
  b := (d:𝓞 E)^2*h.b
  ca := by
    change E.val (algebraMap (𝓞 E) E ((d:𝓞 E)^2*h.a)) = (d:AA)^2*m.a
    simp only [map_mul,map_pow,map_natCast]
    rw [← h.ca]; rfl
  cb := by
    change E.val (algebraMap (𝓞 E) E ((d:𝓞 E)^2*h.b)) = (d:AA)^2*m.b
    simp only [map_mul,map_pow,map_natCast]
    rw [← h.cb]; rfl
  ha := scaled_house hu h.ha
  hb := scaled_house hu h.hb
  gen := h.gen
  spans := h.spans
  height := h.height

theorem MarkFormula.tame_denominator (hm : MarkFormula E P u v m)
    (he : PhysicalChart x z u v e) (ht : TwoRoots e m r w)
    (h : SplitData E m l) (hl : 1 ≤ l)
    (hy : ∀ σ : AA ≃ₐ[E] AA, conjugate (σ.restrictScalars ℚ) (e m.y) = e m.y)
    (hn : Window.NF.MarkedNorm v m l)
    (hx : physicalX m r * (physicalX m r - m.a) ≠ 0) : ¬ Wild E r w l := by
  have ia : IsIntegral ℤ m.a := by rw [← h.ca]; exact h.a.isIntegral_coe.map E.val
  have ib : IsIntegral ℤ m.b := by rw [← h.cb]; exact h.b.isIntegral_coe.map E.val
  obtain ⟨d,hd,hu,_,_,ha⟩ := hn.physical_scale hl ia ib
  obtain ⟨ht',hi⟩ := ha he ht
  intro bad
  apply (hm.scale d hd).tame he ht' (h.scale d hd hu) hl _ hi _ (bad.scale d hd)
  · intro σ
    simp only [Mark.scale,map_mul,map_pow,map_natCast,hy]
  · unfold physicalX
    rw [scaled_constant]
    change _ * (_ - (d:AA)^2*m.a) ≠ 0
    rw [← mul_sub, mul_mul_mul_comm]
    exact mul_ne_zero (by have : (d:AA) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; exact mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ this)) hx

#print axioms MarkFormula.tame_denominator
end
end Buchi.S4
