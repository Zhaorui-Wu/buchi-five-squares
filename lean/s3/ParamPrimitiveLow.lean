import ParamPrimitiveOrbit
import GeometricFrame

/-! The endpoint for a small integral parametrization. Direct integral
coefficient bounds avoid any separate recovery of projective scales. -/

open IntermediateField Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
local notation "KA" => AlgebraicNumbers

namespace Buchi.S3.Param
open Polynomial

variable {E : Type} [Field E] [Algebra KA E] {l : ℝ}

def IntegralCoordinate (l : ℝ) (t b : E) : Prop :=
  ∃ p q : ℤ[X], q ≠ 0 ∧ b * aeval t q = aeval t p ∧
    p.natDegree ≤ B ∧ q.natDegree ≤ B ∧
    (∀ i, |(p.coeff i:ℝ)| ≤ Real.exp ((B:ℝ)^35*l)) ∧
    ∀ i, |(q.coeff i:ℝ)| ≤ Real.exp ((B:ℝ)^35*l)

theorem IntegralCoordinate.unpack {t b : E} (h : IntegralCoordinate l t b)
    (ht : Transcendental KA t) (hb : Transcendental KA b) :
    ∃ p q : ℤ[X], p ≠ 0 ∧ q ≠ 0 ∧ aeval t q ≠ 0 ∧ b * aeval t q = aeval t p ∧
      Controlled p B (B + (B:ℝ)^35*l) ∧ Controlled q B (B + (B:ℝ)^35*l) := by
  obtain ⟨p,q,hq,he,dp,dq,cp,cq⟩ := h
  have hq' : aeval t (q.map (algebraMap ℤ KA)) ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr
      ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ KA)).mpr hq)
  rw [aeval_map_algebraMap] at hq'
  refine ⟨p,q,?_,hq,hq',he,controlledOfCoeffs dp cp,controlledOfCoeffs dq cq⟩
  rintro rfl
  rw [map_zero] at he
  exact mul_ne_zero hb.ne_zero hq' he

private theorem integralBudget (hl : 1 ≤ l) :
    ((B+B:ℕ):ℝ) + (B + (B:ℝ)^35*l + (B + (B:ℝ)^35*l)) ≤ (B:ℝ)^47*l := by
  have hd : (B:ℝ)+B+(B+B^35+(B+B^35)) ≤ (B:ℝ)^47 := by
    exact_mod_cast (show B+B+(B+B^35+(B+B^35)) ≤ B^47 by decide)
  have hh := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ l)
  push_cast
  simp only [add_mul] at hh
  linarith only [hh, le_mul_of_one_le_right (by positivity : 0 ≤ (B:ℝ)) hl]

theorem integralPiece {W : Binary} {a : ℕ} {P Q : ℤ[X]}
    (hl : 1 ≤ l) (hw : W.IsHomogeneous a)
    (hn : P ≠ 0) (hm : Q ≠ 0) (hp : Controlled P B (B + (B:ℝ)^35*l))
    (hq : Controlled Q B (B + (B:ℝ)^35*l)) (hd : affine W ∣ P*Q) :
    coeffLogSup W ≤ (B:ℝ)^47*l := by
  have hc := (hp.mul hq).factor (mul_ne_zero hn hm) hd
  have h := logSup_le (fun i => (hc.coeff i).trans (Real.exp_le_exp.mpr (integralBudget hl)))
    (by positivity) a
  rwa [back hw] at h

end Buchi.S3.Param

open Buchi.S3.Param
namespace Buchi.S4
variable {E : Type} [Field E] [Algebra KA E] [submoduleInProof_4 KA E]
  {t u v : E} {F : Binary} {x z : ℤ} {H : ℕ}

theorem PointedPlane.integralOrbitWindow (h : PointedPlane F x z u v)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (hn : F.totalDegree ≤ B) (horbit : PlaneOrbit F)
    (ht : Transcendental KA t) (htop : KA⟮t⟯ = ⊤)
    (hp : IntegralCoordinate (L (Real.log H)) t u)
    (hq : IntegralCoordinate (L (Real.log H)) t v)
    (hH : (H:ℤ) ≤ z) : H < tower 216 := by
  obtain ⟨p,q,pn,qn,hq',e₁,cp,cq⟩ := hp.unpack ht h.trans
  obtain ⟨r,s,rn,sn,hs',e₂,cr,cs⟩ := hq.unpack ht h.trans_v
  let A : Fractions := ⟨p,q,r,s⟩
  have hg : Graph A F 1 1 t ![u,v] := by
    refine ⟨ht,h.trans,plane_map_zero h.generic,hq',hs',?_,?_⟩
    · simpa [A] using e₁
    · simpa [A] using e₂
  obtain ⟨W,U,V,hm,hW,hU,hV,ho⟩ :=
    hg.exactDegree h.irreducible horbit.noRational h.gen htop
  have hd := hm.cleared hg
  have hl := lambda_one (Real.log_natCast_nonneg H)
  have cw := integralPiece hl hW qn sn cq cs (by simpa [A] using hd.w)
  have cu := integralPiece hl hU pn sn cp cs (by simpa [A] using hd.u)
  have cv := integralPiece hl hV qn rn cq cr (by simpa [A] using hd.v)
  obtain ⟨ι,f,hι,hu,hf,hv⟩ := h.expansion
  let σ : E →ₐ[KA] LaurentSeries KA :=
    { ι with commutes' := fun c => by rw [LaurentSeries.algebraMap_apply]; exact hι c }
  obtain ⟨a,b,hab,hw,hx,hz⟩ := hm.germ (x := x) (z := z) ht htop h.gen σ
    hu hv hf (by simp) horbit.noRational ho hW hU hV
  exact singleOrbitWindow abc mit (hm.positive h.trans hW hU) hn hW hU hV
    (horbit.pullback ho) cw cu cv hab hw hx hz hH

#print axioms PointedPlane.integralOrbitWindow
end Buchi.S4
