import PrimitiveTrace
import WindowFromSamples

open Module IntermediateField AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window
noncomputable section
local notation "K" => AlgebraicNumbers

variable {Ω E I J : Type} [Field Ω] [Algebra K Ω] [Field E] [Algebra ℚ E]
  [FiniteDimensional ℚ E]

/-- Each conjugate lies in the same Laurent series field, with the
chosen number-field embedding applied to all coefficients. -/
def conjugateGerm (σ : E →ₐ[ℚ] K) (w : PowerSeries E) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (PowerSeries.map σ.toRingHom w)

def traceSeries (w : PowerSeries E) (b : E) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => Algebra.trace ℚ E (b * PowerSeries.coeff n w))

theorem traceSeries_eq (w : PowerSeries E) (b : E) :
    PowerSeries.map (algebraMap ℚ K) (traceSeries w b) =
      ∑ σ : E →ₐ[ℚ] K, PowerSeries.C (σ b) * PowerSeries.map σ.toRingHom w := by
  ext n
  simp only [PowerSeries.coeff_map, traceSeries, PowerSeries.coeff_mk,
    map_sum, PowerSeries.coeff_C_mul, trace_eq_sum_embeddings, map_mul, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

theorem traceGerm (ι : Ω →+* LaurentSeries K)
    (hι : ∀ a : K, ι (algebraMap K Ω a) = HahnSeries.C a)
    (b : Basis I ℚ E) (u : J → (E →ₐ[ℚ] K) → Ω)
    (w : J → PowerSeries E) (hw : ∀ j σ, ι (u j σ) = conjugateGerm σ (w j))
    (p : J × I) :
    ι (weightedTrace b id u p) = rationalGerm (traceSeries (w p.1) (b p.2)) := by
  change _ = HahnSeries.ofPowerSeries ℤ K
    (PowerSeries.map (algebraMap ℚ K) (traceSeries _ _))
  rw [traceSeries_eq, map_sum]
  simp only [weightedTrace, Algebra.smul_def, id_eq, map_sum, map_mul, hι, hw,
    conjugateGerm, HahnSeries.ofPowerSeries_C]

theorem tracePoles {x : Ω} (b : Basis I ℚ E)
    (u : J → (E →ₐ[ℚ] K) → Ω)
    (h : ∀ j σ, u j σ ∈ pImpl (natDegreeBound K x)⁻)
    (p : J × I) : weightedTrace b id u p ∈ pImpl (natDegreeBound K x)⁻ :=
  Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (h _ _))

#print axioms traceGerm
end
end Buchi.S4.Window
