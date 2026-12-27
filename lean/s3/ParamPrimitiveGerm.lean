import ParamPrimitiveFixed
import MarkPhysicalGerm

open IntermediateField Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers
local notation "LS" => LaurentSeries KA

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {F W U V : Binary} {a : ℕ} {x z : ℤ}

private theorem nonnegative (s : PowerSeries ℚ) : 0 ≤ (rationalGerm s).order := by
  by_contra! ht
  have h : (rationalGerm s).coeff (rationalGerm s).order = 0 := by
    change ((PowerSeries.map (algebraMap ℚ KA) s : PowerSeries KA) : LS).coeff
      (rationalGerm s).order = 0
    rw [PowerSeries.coeff_coe, ite_eq_left ht]
  rw [HahnSeries.coeff_order_eq_zero.mp h, HahnSeries.order_zero] at ht
  exact lt_irrefl _ ht

private theorem value (s : PowerSeries ℚ) (hs : s.constantCoeff = (x:ℚ)) :
    (rationalGerm s).coeff 0 = (x:KA) := by
  change ((PowerSeries.map (algebraMap ℚ KA) s : PowerSeries KA) : LS).coeff 0 = _
  rw [PowerSeries.coeff_coe]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hs]

theorem PrimitiveMap.germ (h : PrimitiveMap W U V t v)
    (ht : Transcendental KA t) (htop : KA⟮t⟯ = ⊤) (hgen : KA⟮v 0,v 1⟯ = ⊤)
    (σ : E →ₐ[KA] LS) {s s' : PowerSeries ℚ}
    (hs : σ (v 0) = rationalGerm s) (hs' : σ (v 1) = rationalGerm s')
    (hx : s.constantCoeff = (x:ℚ)) (hz : s'.constantCoeff = (z:ℚ))
    (hinf : NoRationalInfinity F) (hp : GeometricPoles F W U V)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a) :
    ∃ r l : ℤ, IsCoprime r l ∧ MvPolynomial.eval ![r,l] W ≠ 0 ∧
      x * MvPolynomial.eval ![r,l] W = MvPolynomial.eval ![r,l] U ∧
      z * MvPolynomial.eval ![r,l] W = MvPolynomial.eval ![r,l] V := by
  refine h.specialize σ ?_ ?_ (hs ▸ value s hx) (hs' ▸ value s' hz) hinf hp hW hU hV
  · intro _
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hf : ∀ i, conjugate τ (σ (v i)) = σ (v i) := by
      intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rw [hs]; exact conjugate_germ τ s
      · rw [hs']; exact conjugate_germ τ s'
    exact congrArg (fun d : LS => d.coeff 0) (h.fixed ht htop hgen σ τ hf)
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [hs]; exact nonnegative _
    · rw [hs']; exact nonnegative _

end Buchi.S3.Param
