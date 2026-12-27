import ParamPole

open Polynomial Buchi.S4 Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

/-- A single orbit of projected poles, with separation and the
four-coordinate geometry required at just one representative. -/
def SeparatedOrbit (W U V : Binary) : Prop :=
  ∃ (z : KA) (y : Fin 5 → KA),
    (∃ i, y i ≠ 0) ∧
    (∀ i, y i ^ 2 = y 0 ^ 2 + i.val * (y 1 ^ 2 - y 0 ^ 2)) ∧
    (∀ σ : KA ≃ₐ[ℚ] KA, σ z = z → ∀ i, σ (y i) = y i) ∧
    ContactInput z y ∧
    ∀ x t : KA, x ≠ 0 ∨ t ≠ 0 → MvPolynomial.aeval ![x,t] W = 0 →
      ∃ σ : KA ≃ₐ[ℚ] KA, MvPolynomial.aeval ![x,t] U / MvPolynomial.aeval ![x,t] V = σ z

variable {W U V : Binary} {a : ℕ}

theorem SeparatedOrbit.boundary (hb : SeparatedOrbit W U V) : Boundary W U V := by
  obtain ⟨z,y,hn,hy,hsep,hc,ho⟩ := hb
  intro x t hn' ht
  obtain ⟨σ,he⟩ := ho x t hn' ht
  rw [he, minpoly.algEquiv_eq]
  exact poleDegree z y hn hy hsep hc

/-- The one-orbit rational-curve branch from §2 to the global tower
bound. No minpoly degree, involution or branch choice is required. -/
theorem singleOrbitWindow
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    {H : ℕ} {x z r s : ℤ}
    (ha : 0 < a) (ha' : a ≤ B) (hW : W.IsHomogeneous a)
    (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a)
    (hb : SeparatedOrbit W U V)
    (cw : coeffLogSup W ≤ (B:ℝ)^47 * L (Real.log H))
    (cu : coeffLogSup U ≤ (B:ℝ)^47 * L (Real.log H))
    (cv : coeffLogSup V ≤ (B:ℝ)^47 * L (Real.log H))
    (hrs : IsCoprime r s) (h0 : MvPolynomial.eval ![r,s] W ≠ 0)
    (hx : x * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] U)
    (hz : z * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] V)
    (hH : (H:ℤ) ≤ z) : H < tower 216 :=
  homogeneousWindow abc mit ha ha' hW hU hV hb.boundary cw cu cv hrs h0 hx hz hH

#print axioms singleOrbitWindow
end Buchi.S3.Param
