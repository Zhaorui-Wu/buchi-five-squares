import FlowLinear

open WittVector
namespace Buchi.S7
noncomputable section
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 R

/-- An independent increase of one coordinate, with all other slots zero. -/
def flowPulse (p : ℕ) [Fact p.Prime] (j : Fin 22) (x : R) : TruncatedWittVector p 22 R :=
  truncate 22 (verschiebung^[j.val] (teichmuller p x))

theorem pulse_base (j : Fin 22) (hj : j ≠ 0) (x : R) :
    base22 p R (flowPulse p j x) = 0 := by
  change (flowPulse p j x).coeff 0 = 0
  rw [flowPulse,coeff_truncate]
  exact iterate_verschiebung_coeff_eq_zero _ (show 0 < j.val by omega)

variable [CharP R p]

theorem pulse_mul (a : W) (j : Fin 22) (x : R) :
    (a * flowPulse p j x).coeff j = (base22 p R a)^(p^j.val) * x := by
  obtain ⟨v,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) a
  have ha : base22 p R (truncate 22 v) = v.coeff 0 := rfl
  rw [ha,flowPulse,← map_mul,coeff_truncate]
  simpa only [Function.iterate_zero_apply,zero_add,pow_zero,pow_one,
    teichmuller_coeff_zero] using iterate_verschiebung_mul_coeff v (teichmuller p x) 0 j.val

/-- Actual first-coordinate and second-coordinate increments. -/
def flowU (T S : W) (Y : Fin 5 → W) (η ξ : W) :=
  shiftT T (flowAt T S Y ξ (some none)) η - T

def flowV (T S : W) (Y : Fin 5 → W) (η ξ l : W) :=
  shiftS T (flowAt T S Y ξ (some none)) η l - S

variable (T S : TruncatedWittVector p 22 R) (Y : Fin 5 → TruncatedWittVector p 22 R)

local notation "T₀" => (base22 p R T)
local notation "S₀" => (base22 p R S)
local notation "Y₀" => (base22 p R ∘ Y)

theorem flow_eta (j : Fin 22) (x : R) :
    (flowU T S Y (flowPulse p j x) 0).coeff j =
        -(flowW T₀ S₀ 1 ^ (p^j.val)) * x ∧
    (flowV T S Y (flowPulse p j x) 0 0).coeff j =
        flowW T₀ S₀ 1 ^ (p^j.val) * x := by
  obtain ⟨a,b,c,hU,hV⟩ := flow_tangent T S Y 0 (flowPulse p j x) 0
  simp only [mul_zero,zero_mul,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at hU hV
  have hneg (z : R) : (-z)^(p^j.val) = -(z^(p^j.val)) := map_neg (iterateFrobenius R p j.val) z
  rw [flowU,flowV,hU,hV,pulse_mul,pulse_mul,map_neg,hneg,flowW_map]
  exact ⟨rfl,rfl⟩

theorem flow_lambda (x : R) :
    (flowV T S Y 0 0 (flowPulse p 0 x)).coeff 0 = flowW T₀ S₀ 0 * x := by
  obtain ⟨a,b,c,_,hV⟩ := flow_tangent T S Y 0 0 (flowPulse p 0 x)
  simp only [mul_zero,zero_mul,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0)] at hV
  rw [flowV,hV,pulse_mul,flowW_map]
  simp

theorem flow_xi (j : Fin 22) (hj : j ≠ 0) (x : R) :
    (flowV T S Y 0 (flowPulse p j x) 0).coeff j = flowB Y₀ ^ (p^j.val) * x := by
  obtain ⟨a,b,c,_,hV⟩ := flow_tangent T S Y (flowPulse p j x) 0 0
  simp only [mul_zero,zero_mul,zero_add,add_zero] at hV
  rw [flowV,hV,show flowB Y * flowPulse p j x + flowPulse p j x ^ 2 * c =
    (flowB Y + flowPulse p j x * c) * flowPulse p j x by ring,pulse_mul,
    map_add,flowB_map,map_mul,pulse_base j hj,zero_mul,add_zero]

#print axioms flow_eta
#print axioms flow_lambda
#print axioms flow_xi
end
end Buchi.S7
