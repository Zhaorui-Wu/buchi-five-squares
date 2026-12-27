import TailTypes
import LatticeArrays

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Lattice

namespace Buchi.S6.Tail
noncomputable section

def size (p : ℕ) := 43 * BuchiS8.A * p^21 / 27
def threshold (p : ℕ) := 824 * size p / 1000

theorem thresholds (p : ℕ) [hp : Fact p.Prime] (w : Vec)
    (hw : ∀ i, w i ≤ 21 * p^21) :
    0 < size p ∧ threshold p ≤ size p + (∑ i, w i) + 42 ∧
    1000 * threshold p ≤ 824 * size p ∧
    10000 * (size p + (∑ i, w i) + 42 - threshold p) ≤ 1761 * size p := by
  have h : ∑ i, w i ≤ 42 * (21 * p^21) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)).trans ?_
    simp
  have hpos : 1 ≤ p^21 := Nat.one_le_pow _ p hp.out.one_le
  have hn : 10^9 * p^21 ≤ size p := by
    unfold size
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (show 10^9 * 27 ≤ 43 * BuchiS8.A by decide +kernel)
  unfold threshold
  omega

theorem spill_gt (p m : ℕ) (h : 824*43*BuchiS8.A*p^21 < 1000*27*m) :
    threshold p < m := by
  unfold threshold size
  rw [show 824 * 43 * BuchiS8.A * p^21 = 824 * (43 * BuchiS8.A * p^21) by ring] at h
  omega

def indexed (u : Vec → XY →₀ ℕ) (hu : Function.Injective u) (a : Finset (XY →₀ ℕ)) :=
  a.preimage u hu.injOn

theorem indexed_iff (u : Vec → XY →₀ ℕ) (hu : Function.Injective u) (a : Finset (XY →₀ ℕ))
    (v : Vec) : v ∈ indexed u hu a ↔ u v ∈ a := Finset.mem_preimage

theorem indexed_card (u : Vec → XY →₀ ℕ) (hu : Function.Injective u)
    (hv : ∀ a, blank a → ∃ v, u v = a)
    (s : Finset (XY →₀ ℕ)) (h : ∀ a ∈ s, blank a) : (indexed u hu s).card = s.card := by
  classical
  have hs : (indexed u hu s).image u = s := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact (indexed_iff u hu s v).mp hv
    · intro ha
      obtain ⟨v,rfl⟩ := hv a (h a ha)
      exact Finset.mem_image.mpr ⟨v, (indexed_iff u hu s v).mpr ha, rfl⟩
  exact (Finset.card_image_of_injective _ hu).symm.trans (congrArg Finset.card hs)

end
end Buchi.S6.Tail
