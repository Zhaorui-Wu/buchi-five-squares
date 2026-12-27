import PairFactorBase

open Finset
namespace Buchi.S5

noncomputable def pairWeight (d : Fin 10 → Fin 5 → ℕ) (h : ℝ) : ℝ :=
  ∑ ν, Real.log (pairU d ν) / h

/-- Passing to the two largest valuations costs at most six powers of two;
    the four roots other than the first each contribute at least log(H/3). -/
theorem pair_weight (Y : Fin 5 → ℕ) (d : Fin 10 → Fin 5 → ℕ) (H : ℕ)
    (hd : PairFactors Y d) (hh : 1 < H) (hy : ∀ i, 0 < Y i)
    (hu : ∀ i, Y i ≤ H) (hl : ∀ i, i ≠ 0 → H ≤ 3 * Y i) :
    4 + Real.log (Y 0) / Real.log H - 12 / Real.log H ≤ pairWeight d (Real.log H) ∧
      pairWeight d (Real.log H) ≤ 5 := by
  have hH : 1 < (H : ℝ) := by exact_mod_cast hh
  have hlog := Real.log_pos hH
  have hY (i : Fin 5) : 0 < (Y i : ℝ) := Nat.cast_pos.mpr (hy i)
  have hU (ν : Fin 10) : 0 < (pairU d ν : ℝ) := Nat.cast_pos.mpr (hd.u_pos ν)
  have hm : 0 < ∏ ν, (pairU d ν : ℝ) := prod_pos fun ν _ => hU ν
  have hn : 0 < ∏ i, (Y i : ℝ) := prod_pos fun i _ => hY i
  have hupper := Real.log_le_log hm (show (∏ ν, (pairU d ν : ℝ)) ≤ ∏ i, (Y i : ℝ)
    by exact_mod_cast hd.upper)
  have hlower := Real.log_le_log hn (show (∏ i, (Y i : ℝ)) ≤ 2^6 * ∏ ν, (pairU d ν : ℝ)
    by exact_mod_cast hd.lower)
  rw [Real.log_mul (by positivity) hm.ne', Real.log_pow] at hlower
  rw [Real.log_prod (fun ν _ => (hU ν).ne'), Real.log_prod (fun i _ => (hY i).ne')]
    at hupper hlower
  rw [pairWeight, ← sum_div, le_div_iff₀ hlog, div_le_iff₀ hlog]
  constructor
  · rw [sub_mul, add_mul, div_mul_cancel₀ _ hlog.ne', div_mul_cancel₀ _ hlog.ne']
    have htail : ∑ _ : Fin 4, (Real.log H - Real.log 3) ≤
        ∑ i : Fin 4, Real.log (Y i.succ) := by
      refine sum_le_sum fun i _ => ?_
      have h := Real.log_le_log (zero_lt_one.trans hH)
        (show (H : ℝ) ≤ 3 * (Y i.succ : ℝ) by
          exact_mod_cast hl i.succ (Fin.succ_ne_zero i))
      rw [Real.log_mul (by norm_num) (hY _).ne'] at h
      linarith
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htail
    rw [Fin.sum_univ_succ] at hlower
    have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ 2*2 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h3
    push_cast at hlower htail
    linarith only [hlower, htail, h3, Real.log_two_lt_d9]
  · refine hupper.trans ?_
    have hs : (∑ i, Real.log (Y i)) ≤ ∑ _ : Fin 5, Real.log H :=
      sum_le_sum fun i _ => Real.log_le_log (hY i) (Nat.cast_le.mpr (hu i))
    simpa using hs

#print axioms pair_weight
end Buchi.S5
