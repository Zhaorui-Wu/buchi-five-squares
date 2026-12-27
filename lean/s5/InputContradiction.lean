import InputReady
import PairFactor
import RootGcd
import InputMoment
import MomentDual
import MordellReturnWindow
open Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06 MvPolynomial
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap
local notation "scale" => (16*(M₁:ℝ))
local notation "c₀" => (invC:ℝ)⁻¹

variable {Y : Roots} {H : ℕ}
local notation "hh" => Real.log H

/- From the original five roots and moment witness, with *no* prior
choice of prime, test polynomials, labels, costs or mod-p data. -/
set_option maxHeartbeats 2000000 in
theorem witness_excludes (hprime : PrimeBudget) (hY : RootBounds Y H)
    (hb : (Numeric.F primeK:ℝ) ≤ hh) (hl : 12 ≤ hh)
    (hc : 12*(divisorOrder:ℝ) ≤ hh) (m : Witness Y hh) : False := by
  obtain ⟨d,hd⟩ := pair_factor Y hY.pos (root_gcd Y (T Y) (S Y) hY.formula)
  refine contact_contradiction (values m d) (equations m.shift) pairs x y t u v w
    (weights m d) (caps m d) hprime (eval_eq m d hd hY.diff)
    (weight_upper hY m d hd) (weight_nonneg hY m d) (weight_x hY m d)
    (weight_y hY m d) hY.axis m.shift ⟨.inl (), rfl⟩ (moment_mem m.shift)
    root c₀ (by positivity) ?_ rfl rfl (fun i => ⟨.inr (.inl i), rfl⟩)
    (fun a => md (a,false)) (fun a => md (a,true)) (fun _ => rfl) ?_ ?_
    (Real.log (Y 0)/hh) (pairWeight d hh) hh hY.T_weight
    (fun i => ⟨by simp [root,x], weight_root hY m d i⟩) (tests_lower d hY hd)
    ((div_le_one hY.log_pos).mpr hc) rfl (scale*hh) (data_ready m d hY hd hb hl)
  · intro j hj
    unfold weights
    rw [val_v m d j hj]
    exact m.cost j hj
  · intro a
    simp [md,part]
  · intro a
    exact ⟨pair_ne a, valid _ _, valid _ _⟩

private theorem tower_cast (n : ℕ) :
    (2:ℝ)^((2:ℝ)^((2:ℝ)^(n:ℝ))) = ↑(Buchi.S4.Window.tower n) := by
  have castpow (i : ℕ) : (2:ℝ)^(i:ℝ) = ↑((2:ℕ)^i) := by
    rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  unfold Buchi.S4.Window.tower
  rw [castpow,castpow,castpow]

private theorem threshold_cast (n N : ℕ) (hn : Buchi.S4.Window.tower n ≤ N) :
    (2:ℝ)^((2:ℝ)^((2:ℝ)^(n:ℝ))) ≤ (N:ℝ) := by
  rw [tower_cast]
  exact Nat.cast_le.mpr hn

theorem tower_budget (hH : Buchi.S4.Window.tower 216 ≤ H) :
    (Numeric.F primeK:ℝ) ≤ hh := by
  apply (Numeric.large_height (H := (H:ℝ)) _).le
  unfold tower216
  rw [show (216:ℝ) = ((216:ℕ):ℝ) by norm_num]
  exact threshold_cast 216 H hH

#print axioms witness_excludes
#print axioms tower_budget
end
end Buchi.S5.Input
