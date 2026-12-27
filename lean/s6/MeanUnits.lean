import TailCoords

/-! §6. Divide each gap by the unit of its level, saving the remainder.
Adding one on the return map makes all gaps strictly positive; the
rounding loss including that shift is at most one unit per coordinate. -/

open Finset Buchi.S6.Tail
namespace Buchi.S6.Mean
noncomputable section

def unit (p : ℕ) : Vec := fun i => p^level i

def cells (p : ℕ) : Finset Vec :=
  Fintype.piFinset fun i => Finset.range (unit p i)

def splitGap (p : ℕ) (v : Vec) : Vec × Vec :=
  (fun i => v i / unit p i, fun i => v i % unit p i)

def mergeGap (p : ℕ) (z : Vec × Vec) : Vec :=
  fun i => z.1 i * unit p i + z.2 i + 1

def mass (p : ℕ) (s : Finset (Fin 42)) (v : Vec) : ℕ :=
  ∑ i ∈ s, v i * unit p i

theorem unit_pos (p : ℕ) [Fact p.Prime] (i : Fin 42) : 0 < unit p i :=
  pow_pos (Fact.out : p.Prime).pos _

theorem cells_lt (p : ℕ) {v : Vec} (h : v ∈ cells p) (i : Fin 42) : v i < unit p i :=
  mem_range.mp (Fintype.mem_piFinset.mp h i)

theorem cells_pos (p : ℕ) [Fact p.Prime] : 0 < (cells p).card :=
  card_pos.mpr ⟨0, Fintype.mem_piFinset.mpr fun i => mem_range.mpr (unit_pos p i)⟩

theorem splitGap_cells (p : ℕ) [Fact p.Prime] (v : Vec) : (splitGap p v).2 ∈ cells p :=
  Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ (unit_pos p i))

theorem splitGap_inj (p : ℕ) [Fact p.Prime] : Function.Injective (splitGap p) := by
  have h : Function.LeftInverse (fun (z : Vec × Vec) i => z.1 i * unit p i + z.2 i)
      (splitGap p) := by
    intro v
    funext i
    exact Nat.div_add_mod' (v i) (unit p i)
  exact h.injective

private theorem recover (p : ℕ) [Fact p.Prime] (z : Vec × Vec) (hz : z.2 ∈ cells p) :
    splitGap p (fun i => mergeGap p z i - 1) = z := by
  simp only [mergeGap, Nat.add_sub_cancel]
  apply Prod.ext
  · funext i
    change (z.1 i * unit p i + z.2 i) / unit p i = z.1 i
    rw [Nat.mul_comm, Nat.mul_add_div (unit_pos p i),
      Nat.div_eq_of_lt (cells_lt p hz i), Nat.add_zero]
  · funext i
    exact Nat.mul_add_mod_of_lt (cells_lt p hz i)

theorem mergeGap_inj (p : ℕ) [Fact p.Prime] :
    Set.InjOn (mergeGap p) {z | z.2 ∈ cells p} := by
  intro z hz w hw he
  have h := recover p z hz
  rw [he, recover p w hw] at h
  exact h.symm

theorem mergeGap_pos (p : ℕ) (z : Vec × Vec) (i : Fin 42) : 0 < mergeGap p z i :=
  Nat.succ_pos _

theorem split_mass (p : ℕ) (s : Finset (Fin 42)) (v : Vec) :
    mass p s (splitGap p v).1 ≤ ∑ i ∈ s, v i :=
  sum_le_sum fun i _ => Nat.div_mul_le_self (v i) (unit p i)

theorem split_energy (p : ℕ) (v : Vec) :
    (∑ i, (splitGap p v).1 i * wgt p i) ≤ ∑ i, v i * level i := by
  apply sum_le_sum
  intro i _
  change v i / unit p i * (level i * unit p i) ≤ _
  rw [Nat.mul_comm (level i), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

private theorem merge_le (p : ℕ) [Fact p.Prime] (z : Vec × Vec) (hz : z.2 ∈ cells p)
    (i : Fin 42) : mergeGap p z i ≤ z.1 i * unit p i + p^21 := by
  have hl : unit p i ≤ p^21 :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (level_bounds i).2
  rw [mergeGap, Nat.add_assoc]
  exact Nat.add_le_add_left ((cells_lt p hz i).trans_le hl) _

theorem merge_mass (p : ℕ) [Fact p.Prime] (s : Finset (Fin 42)) (z : Vec × Vec)
    (hz : z.2 ∈ cells p) :
    (∑ i ∈ s, mergeGap p z i) ≤ mass p s z.1 + 42*p^21 := by
  refine (sum_le_sum (s := s) (fun i _ => merge_le p z hz i)).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mass]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using card_le_univ s)) _

theorem merge_energy (p : ℕ) [Fact p.Prime] (z : Vec × Vec) (hz : z.2 ∈ cells p) :
    (∑ i, mergeGap p z i * level i) ≤ (∑ i, z.1 i * wgt p i) + 882*p^21 := by
  have h (i : Fin 42) : mergeGap p z i * level i ≤ z.1 i * wgt p i + 21*p^21 := by
    refine (Nat.mul_le_mul_right _ (merge_le p z hz i)).trans ?_
    change _ ≤ z.1 i * (level i * unit p i) + 21*p^21
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (unit p i), Nat.mul_comm (p^21)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (level_bounds i).2) _
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, ← Nat.mul_assoc]

#print axioms splitGap_inj
#print axioms mergeGap_inj
#print axioms split_energy
#print axioms merge_energy
end
end Buchi.S6.Mean
