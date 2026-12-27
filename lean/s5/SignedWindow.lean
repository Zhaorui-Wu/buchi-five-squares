import ShortReturn
open Buchi.S4.Window Buchi.S11.Source06
namespace Buchi.S5
noncomputable section

/-- Original signed integer input. No assumptions on the distinctness,
signs, order of the roots, or extendibility to a sixth square. -/
def BuchiFive (z : Fin 5 → ℤ) : Prop :=
  z 2 ^ 2 - 2*z 1 ^ 2 + z 0 ^ 2 = 2 ∧
  z 3 ^ 2 - 2*z 2 ^ 2 + z 1 ^ 2 = 2 ∧
  z 4 ^ 2 - 2*z 3 ^ 2 + z 2 ^ 2 = 2

def Consecutive (z : Fin 5 → ℤ) : Prop :=
  ∃ v : ℤ, ∀ i, z i ^ 2 = (v + (i.val:ℤ)) ^ 2

def magnitudes (z : Fin 5 → ℤ) : Roots := fun i => (z i).natAbs

theorem unsigned_sq (a : ℤ) : (a.natAbs:ℤ)^2 = a^2 := by
  rw [Int.natCast_natAbs, sq_abs]

theorem BuchiFive.magnitudes_diff {z} (h : BuchiFive z) : SecondDiff (magnitudes z) := by
  simpa only [BuchiFive, SecondDiff, magnitudes, unsigned_sq] using h

theorem reverse_consecutive {z : Fin 5 → ℤ} (hc : Consecutive (fun i => z i.rev)) :
    Consecutive z := by
  obtain ⟨v,hv⟩ := hc
  refine ⟨-v-4, fun i => ?_⟩
  have he := hv i.rev
  simp only [Fin.rev_rev] at he
  rw [he, show (i.rev.val:ℤ) = 4 - i.val by fin_cases i <;> decide]
  ring

def NatConsecutive (Y : Roots) : Prop := Consecutive (fun i => (Y i:ℤ))

theorem orient_big {z : Fin 5 → ℤ} (h : BuchiFive z) (hne : ¬ Consecutive z)
    (hbig : ¬ ∀ i, (z i).natAbs < tower 216) :
    ∃ (Y : Roots) (H : ℕ), RootBounds Y H ∧ ¬ NatConsecutive Y ∧ tower 216 ≤ H := by
  push Not at hbig
  obtain ⟨i,hi⟩ := hbig
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (magnitudes z) Finset.univ_nonempty
  have hH := hi.trans (hj i (Finset.mem_univ i))
  have hh : 100 ≤ magnitudes z j := by
    have hp : (100:ℝ) ≤ Real.log (magnitudes z j) :=
      le_trans (show (100:ℝ) ≤ dy 7 by norm_num [dy])
        ((dy_mono (by decide : 7 ≤ 2^216-1)).trans (log_window hH))
    exact_mod_cast hp.trans (Real.log_le_self (by positivity))
  obtain ⟨Y,hY,hb⟩ := root_window (magnitudes z) _ h.magnitudes_diff
    (fun a => hj a (Finset.mem_univ a)) ⟨j,rfl⟩ hh
  refine ⟨Y,_,hb,?_,hH⟩
  rintro ⟨v,hv⟩
  apply hne
  rcases hY with rfl|rfl
  · exact ⟨v, fun a => (unsigned_sq _).symm.trans (hv a)⟩
  · exact reverse_consecutive ⟨v, fun a => (unsigned_sq _).symm.trans (hv a)⟩

#print axioms orient_big
end
end Buchi.S5
