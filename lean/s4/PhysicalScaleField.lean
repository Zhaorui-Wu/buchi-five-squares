import PhysicalTame
import RootRescale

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

omit [submoduleInProof_4 AA D] [NumberField E] in
theorem MarkFormula.scale (hm : MarkFormula E P u v m) (d : ℕ) (hd : 0 < d) :
    MarkFormula E P u v (m.scale d hd) := by
  obtain ⟨ha,N,a,b,hx⟩ := hm
  refine ⟨mul_mem (pow_mem (E.natCast_mem d) 2) ha, N,(d:E)^2*a,(d:E)^2*b,?_⟩
  simp only [Mark.scale,hx,IntermediateField.coe_mul,IntermediateField.coe_pow,
    show ((d:E):AA) = (d:AA) from map_natCast E.val d,map_mul,map_pow,map_natCast]
  ring

theorem scaled_house {d : ℕ} {a : 𝓞 E}
    (hd : (d:ℝ) ≤ Real.exp (3*((B:ℝ)^72*l)))
    (ha : ∀ ψ : E →+* ℂ, ‖ψ (a:E)‖ ≤ Real.exp (2*((B:ℝ)^72*l))) :
    ∀ ψ : E →+* ℂ, ‖ψ (((d:𝓞 E)^2*a:𝓞 E):E)‖ ≤ Real.exp (8*((B:ℝ)^72*l)) := by
  intro ψ
  change ‖ψ (algebraMap (𝓞 E) E _)‖ ≤ _
  simp only [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2) (ha ψ)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_two,← Real.exp_add,← Real.exp_add]; congr 1; ring

#print axioms MarkFormula.scale
#print axioms scaled_house
end
end Buchi.S4
