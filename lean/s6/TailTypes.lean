import Mathlib

namespace Buchi.S6.Tail
noncomputable section

abbrev Vec := Fin 42 → ℕ
def front : Finset (Fin 42) := Finset.univ.filter fun i => i.val < 21

def dots (n : ℕ) : Finset Vec :=
  (Fintype.piFinset fun _ => Finset.range (n+1)).filter fun v => ∑ i, v i ≤ n

theorem mem_dots {n : ℕ} {v : Vec} : v ∈ dots n ↔ ∑ i, v i ≤ n := by
  refine (Finset.mem_filter).trans (and_iff_right_of_imp ?_)
  intro h
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
  exact (Finset.single_le_sum (f := v) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

def heavy (n l : ℕ) := (dots n).filter fun v => l < ∑ i ∈ front, v i
def cuts (n : ℕ) := (Finset.range n).powersetCard 42
def rare (n l : ℕ) := (cuts n).filter fun s => (s ∩ Finset.range l).card ≤ 20
def hyper (n l : ℕ) := ∑ j ∈ Finset.range 21, l.choose j * (n-l).choose (42-j)

end
end Buchi.S6.Tail
