import ParamPrimitiveGerm
import GeometricModel

/-! §3 with no primitive triple, degree, coefficient bounds or integral
parameter as inputs. The low-height parameter may differ from the local one. -/

open IntermediateField Buchi.S3.Param Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] [submoduleInProof_4 KA E]
  {t u v : E} {F : Binary} {x z : ℤ} {H : ℕ}

theorem PointedPlane.poulakisGermWindow (h : PointedPlane F x z u v)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (hn : F.totalDegree ≤ B) (hc : coeffLogSup F ≤ L (Real.log H))
    (hinf : NoRationalInfinity F)
    (ht : Transcendental KA t) (htop : KA⟮t⟯ = ⊤)
    (hp : PoulakisCoordinate (L (Real.log H)) t u)
    (hq : PoulakisCoordinate (L (Real.log H)) t v)
    (horbit : ∀ W U V, GeometricPoles F W U V → SeparatedOrbit W U V)
    (hH : (H:ℤ) ≤ z) : H < tower 216 := by
  by_cases hpos : 0 < H
  swap
  · rw [show H = 0 by omega]
    exact tower_pos _
  have hz : z ≠ 0 := ne_of_gt ((show (0:ℤ) < H by exact_mod_cast hpos).trans_le hH)
  obtain ⟨W,U,V,hm,hW,hU,hV,ho,cw,cu,cv⟩ :=
    poulakisPrimitive (v := ![u,v]) (lambda_one (Real.log_natCast_nonneg H))
      h.irreducible hn hc hinf h.physical hz ht h.trans (plane_map_zero h.generic)
      h.gen htop hp hq
  obtain ⟨ι,s,hι,hu,hs,hv⟩ := h.expansion
  let σ : E →ₐ[KA] LaurentSeries KA :=
    { ι with commutes' := fun c => by rw [LaurentSeries.algebraMap_apply]; exact hι c }
  obtain ⟨r,l,hrl,hw,hx,hz'⟩ := hm.germ (x := x) (z := z) ht htop h.gen σ
    hu hv hs (by simp) hinf ho hW hU hV
  exact singleOrbitWindow abc mit (hm.positive h.trans hW hU) hn hW hU hV
    (horbit W U V ho) cw cu cv hrl hw hx hz' hH

#print axioms PointedPlane.poulakisGermWindow
end Buchi.S4
