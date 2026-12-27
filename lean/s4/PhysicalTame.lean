import RootFromCubic
import PhysicalOrdinate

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

structure SmallSplit (E : IntermediateField ℚ AA) [NumberField E]
    (m : Mark AA D) (l : ℝ) where
  a : 𝓞 E
  b : 𝓞 E
  ca : ((a:E):AA) = m.a
  cb : ((b:E):AA) = m.b
  ha : ∀ ψ : E →+* ℂ, ‖ψ (a:E)‖ ≤ Real.exp (8*((B:ℝ)^72*l))
  hb : ∀ ψ : E →+* ℂ, ‖ψ (b:E)‖ ≤ Real.exp (8*((B:ℝ)^72*l))
  gen : Set E
  spans : IntermediateField.adjoin ℚ gen = ⊤
  height : ∀ z ∈ gen, absoluteLogHeight z ≤ (B:ℝ)^75*l

omit [submoduleInProof_4 AA D] in
theorem SmallSplit.distinct (h : SmallSplit E m l) : h.a*h.b*(h.a-h.b) ≠ 0 := by
  have H := mul_ne_zero (mul_ne_zero m.ha m.hb) (sub_ne_zero.mpr m.hab)
  rw [← h.ca, ← h.cb] at H
  intro hz
  apply H
  have eq := congrArg (fun z : 𝓞 E => E.val (algebraMap (𝓞 E) E z)) hz
  simp only [map_mul,map_sub,map_zero] at eq
  exact eq

theorem MarkFormula.tame (hm : MarkFormula E P u v m)
    (he : PhysicalChart x z u v e) (ht : TwoRoots e m r w)
    (h : SmallSplit E m l) (hl : 1 ≤ l)
    (hy : ∀ σ : AA ≃ₐ[E] AA, conjugate (σ.restrictScalars ℚ) (e m.y) = e m.y)
    (hi : IsIntegral ℤ (physicalX m r))
    (hx : physicalX m r * (physicalX m r - m.a) ≠ 0) : ¬ Wild E r w l := by
  have hb : m.b ∈ E := h.cb ▸ (h.b:E).property
  have ia : IsIntegral ℤ m.a := by
    rw [← h.ca]; exact h.a.isIntegral_coe.map E.val
  have ib : IsIntegral ℤ m.b := by
    rw [← h.cb]; exact h.b.isIntegral_coe.map E.val
  obtain ⟨p,q,hp,_,hc,ip,iq⟩ := hm.physical_point_integral he ht hb hy hi ia ib
  let X : 𝓞 E := ⟨p,ip⟩
  let Y : 𝓞 E := ⟨q,iq⟩
  have eq : Y^2 = X*(X-h.a)*(X-h.b) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_mul,map_mul,map_sub,map_sub]
    rw [show (⟨m.a,hm.1⟩ : E) = (h.a:E) from Subtype.ext h.ca.symm,
      show (⟨m.b,hb⟩ : E) = (h.b:E) from Subtype.ext h.cb.symm] at hc
    exact hc
  have hn : X*(X-h.a) ≠ 0 := by
    intro h0
    have eq0 := congrArg (fun z : 𝓞 E => E.val (algebraMap (𝓞 E) E z)) h0
    simp only [map_mul,map_sub,map_zero] at eq0
    rw [← hp,← h.ca] at hx
    exact hx eq0
  apply not_wild_of_cubic X h.a h.b Y h.distinct hn eq _ _ hl h.ha h.hb h.spans h.height
  · change constantCoeff r ^ 2 = E.val (algebraMap (𝓞 E) E (h.a*X))
    rw [map_mul,map_mul]
    change constantCoeff r ^ 2 = ((h.a:E):AA) * (p:AA)
    rw [h.ca,hp,physicalX,mul_div_cancel₀ _ m.ha]
  · rw [h.ca,← map_pow,ht.2,map_sub,PowerSeries.constantCoeff_C]

#print axioms MarkFormula.tame
end
end Buchi.S4
