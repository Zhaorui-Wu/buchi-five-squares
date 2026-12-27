import PointedMark
import ParamChart

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3 Buchi.S4.Window.NF

variable {e : D →ₐ[AA] LaurentSeries AA} {E : IntermediateField ℚ AA}

theorem PhysicalChart.fixed_uv (he : PhysicalChart x z u v e) (σ : AA ≃ₐ[ℚ] AA) :
    conjugate σ (e u) = e u ∧ conjugate σ (e v) = e v := by
  obtain ⟨⟨s,hs,_⟩,hv⟩ := he
  rw [hs,hv]
  exact ⟨conjugate_germ σ s,conjugate_germ σ _⟩

theorem fixed_polynomial (σ : AA ≃ₐ[E] AA) {w : D}
    (hw : conjugate (σ.restrictScalars ℚ) (e w) = e w) (p : Polynomial E) :
    conjugate (σ.restrictScalars ℚ) (e (Polynomial.aeval w (p.map E.val.toRingHom))) =
      e (Polynomial.aeval w (p.map E.val.toRingHom)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,map_add,hp,hq]
  | monomial i c =>
    rw [Polynomial.map_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_mul,map_pow,
      e.commutes,map_mul,map_pow,hw,conjugate_const]
    have hc : (σ.restrictScalars ℚ) (E.val.toRingHom c) = E.val.toRingHom c := σ.commutes c
    rw [hc]

theorem PhysicalChart.fixed_section (he : PhysicalChart x z u v e) (σ : AA ≃ₐ[E] AA)
    {n : ℕ} (A : ℤ) (q : Fin n → Polynomial ℤ) (N : Fin n → Polynomial E) :
    conjugate (σ.restrictScalars ℚ) (e (RR.sectionValue A q v u N)) =
      e (RR.sectionValue A q v u N) := by
  obtain ⟨hu,hv⟩ := he.fixed_uv (σ.restrictScalars ℚ)
  rw [RR.sectionValue,map_div₀,map_div₀,fixed_polynomial σ hv,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,fixed_polynomial σ hv,map_pow,map_pow,map_mul,map_mul,hu,
    map_intCast,map_intCast]

#print axioms PhysicalChart.fixed_section
end
end Buchi.S4
