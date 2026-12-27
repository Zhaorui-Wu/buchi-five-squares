import PoleCharts

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA} [NumberField E]
  {K I : Type} [Field K] [NumberField K] [Algebra E K] [IsGalois E K] [Fintype I]
  {q : valuationSubringInProof AA D}


open scoped Classical
variable {b : Row K} {φ : K →ₐ[E] AA} {p : valuationSubringInProof AA D}

omit [IsGalois E K] [NumberField K] [NumberField E] in
theorem ChartAt.toRow (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hb : ChartAt P u v φ p b) (q : valuationSubringInProof AA D) :
    ∃ c : Row K, (0 < c.e ∧ c.e ≤ B) ∧
      (∀ z, c.origin = some z → Polynomial.aeval z (polarDet P E) = 0) ∧
      c.RealizedAt φ v ((planeA P:D)*u) q 2 (4*B^2+8) (P.degreeOf 0) (polarDet P E) p := by
  obtain ⟨ι,hv,hx,hy,he⟩ := hb
  let c := { b with order := b.threshold (4*B^2+8) (P.degreeOf 0) (if p=q then 2 else 0) (polarDet P E) }
  refine ⟨c,?_,?_,ι,hv,hx,hy,rfl⟩
  · change 0 < b.e ∧ b.e ≤ B
    cases ha : b.origin with
    | none =>
      rw [ha] at he
      exact ⟨he.1, Int.ofNat_le.mp (he.2.trans_le (h.pole_order_le ht hd p))⟩
    | some α =>
      rw [ha] at he
      exact ⟨he.1, Int.ofNat_le.mp (he.2.1.trans_le (h.fiber_order_le ht hd p (φ α)))⟩
  · intro z hz
    change b.origin = some z at hz
    rw [hz] at he
    exact he.2.2

omit [IsGalois E K] [NumberField K] [NumberField E] in
theorem Row_identity (b : Row K) : b.conj (1 : K ≃ₐ[E] K) = b := by
  obtain ⟨w,r,s,f⟩ := b
  simp only [Row.conj,Row.mk.injEq]
  have hm : PowerSeries.map (1 : K ≃ₐ[E] K).toRingEquiv.toRingHom f = f := by
    ext i
    rw [PowerSeries.coeff_map]; rfl
  cases w <;> simp <;> exact hm

#print axioms ChartAt.toRow
end
end Buchi.S4
