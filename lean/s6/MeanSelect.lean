import MeanUnits
import MeanDefs
import TailGrid

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Tail Buchi.S6.Lattice
namespace Buchi.S6.Mean
noncomputable section

def selectGrid (p u v : ℕ) [Fact p.Prime] :=
  (indexed unpack unpack_inj (arrays p)).filter
    (fun z => mass p front z ≤ u ∧ mass p frontᶜ z ≤ v)

theorem mem_selectGrid (p u v : ℕ) [Fact p.Prime] (z : Vec) :
    z ∈ selectGrid p u v ↔ (∑ i, z i * wgt p i) ≤ size p ∧
      mass p front z ≤ u ∧ mass p frontᶜ z ≤ v := by
  rw [selectGrid, Finset.mem_filter, indexed_iff, arrays_iff, wgt_sum, size,
    and_iff_right (unpack_blank z)]

theorem mass_front (p : ℕ) (z : Vec) :
    mass p front z = Finsupp.weight (yWeight p) (unpack z) := by
  rw [unpack_weight, mass, front, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < 21 <;> simp [yWeight, coord, baseWeight, unit, h]

theorem mass_back (p : ℕ) (z : Vec) :
    mass p frontᶜ z = Finsupp.weight (xWeight p) (unpack z) := by
  have hc : frontᶜ = Finset.univ.filter (fun i : Fin 42 => ¬ i.val < 21) := by
    ext i
    simp [front]
  rw [unpack_weight, mass, hc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < 21 <;> simp [xWeight, coord, baseWeight, unit, h]

/-- The first half of the array is Y, hence the reversed threshold order. -/
theorem select_emp (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((selectGrid p ⌊y*mesh p⌋₊ ⌊x*mesh p⌋₊).card : ℝ) =
      emp (arrays p) (X p) (Y p) x y := by
  classical
  let s := (arrays p).filter (fun a => X p a ≤ x ∧ Y p a ≤ y)
  have h : selectGrid p ⌊y*mesh p⌋₊ ⌊x*mesh p⌋₊ = indexed unpack unpack_inj s := by
    ext z
    unfold s
    rw [selectGrid, Finset.mem_filter, indexed_iff, indexed_iff,
      Finset.mem_filter, mass_front, mass_back, X, Y, div_le_iff₀ (mesh_pos p),
      div_le_iff₀ (mesh_pos p), Nat.le_floor_iff (mul_nonneg hy (mesh_pos p).le),
      Nat.le_floor_iff (mul_nonneg hx (mesh_pos p).le)]
    exact and_congr_right fun _ => and_comm
  have hb (a) (ha : a ∈ s) : blank a :=
    ((arrays_iff p a).mp (Finset.mem_filter.mp ha).1).1
  rw [h, indexed_card unpack unpack_inj unpack_surj s hb]
  simp only [emp, step, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, s]

#print axioms mem_selectGrid
#print axioms select_emp
end
end Buchi.S6.Mean
