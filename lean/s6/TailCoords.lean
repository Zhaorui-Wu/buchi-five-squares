import TailTypes
import LatticeArrays

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S9 Buchi.S10 Buchi.S6.Lattice
namespace Buchi.S6.Tail
noncomputable section

/-- Levels 1 through 21, first in the second vector, then in the first. -/
def level (i : Fin 42) : ℕ := if i.val < 21 then i.val+1 else i.val-20

theorem level_bounds (i : Fin 42) : 0 < level i ∧ level i ≤ 21 := by
  unfold level
  split <;> omega

def coord (i : Fin 42) : XY :=
  ⟨(if i.val < 21 then 1 else 0, level i), Nat.lt_succ_of_le (level_bounds i).2⟩

theorem coord_inj : Function.Injective coord := by
  have h (i : Fin 42) : (if (coord i).1.1 = 1 then (coord i).1.2 - 1
      else (coord i).1.2 + 20) = i.val := by
    by_cases hi : i.val < 21 <;> simp [coord,level,hi]
    omega
  intro i j hij
  apply Fin.ext
  rw [← h i, hij, h j]

theorem coord_range (x : XY) : x ∈ Set.range coord ↔ 0 < x.1.2 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (level_bounds i).1
  · rcases x with ⟨⟨k,j⟩,hj⟩
    change j < 22 at hj
    change 0 < j → _
    intro h
    fin_cases k
    · refine ⟨⟨j+20, by omega⟩, Subtype.ext ?_⟩
      simp [coord,level,show ¬ j+20 < 21 by omega]
    · refine ⟨⟨j-1, by omega⟩, Subtype.ext ?_⟩
      simp [coord,level,show j-1 < 21 by omega,Nat.sub_add_cancel h]

def unpack (v : Vec) : XY →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm v).mapDomain coord

def wgt (p : ℕ) : Vec := fun i => level i * p^level i

theorem unpack_blank (v : Vec) : blank (unpack v) := by
  constructor
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rw [coord_range]; exact Nat.lt_irrefl 0)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rw [coord_range]; exact Nat.lt_irrefl 0)

theorem unpack_inj : Function.Injective unpack :=
  fun _ _ h => Finsupp.equivFunOnFinite.symm.injective (Finsupp.mapDomain_injective coord_inj h)

theorem unpack_surj (a : XY →₀ ℕ) (h : blank a) : ∃ v, unpack v = a := by
  refine ⟨Finsupp.equivFunOnFinite (Finsupp.comapDomain coord a coord_inj.injOn), ?_⟩
  rw [unpack,Equiv.symm_apply_apply]
  apply Finsupp.mapDomain_comapDomain _ coord_inj
  intro x ha
  apply (coord_range x).mpr
  have hn := Finsupp.mem_support_iff.mp ha
  rcases x with ⟨⟨k,j⟩,hj⟩
  cases j with
  | zero =>
    apply False.elim
    apply hn
    fin_cases k
    · exact h.1
    · exact h.2
  | succ j => exact Nat.succ_pos _

theorem unpack_weight (w : XY → ℕ) (v : Vec) :
    Finsupp.weight w (unpack v) = ∑ i, v i * w (coord i) := by
  rw [unpack,Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj coord_inj,
    Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.coe_equivFunOnFinite_symm,smul_eq_mul]

theorem wgt_sum (p : ℕ) (v : Vec) :
    (∑ i, v i * wgt p i) = Finsupp.weight (energy p) (unpack v) := by
  rw [unpack_weight]
  rfl

theorem wgt_front (p : ℕ) (v : Vec) :
    (∑ i ∈ front, v i * wgt p i) =
      Finsupp.weight (secondEnergy p) ((unpack v).mapDomain slotEquiv) := by
  have he : Finsupp.weight (secondEnergy p) ((unpack v).mapDomain slotEquiv) =
      Finsupp.weight (secondEnergy p ∘ slotEquiv) (unpack v) := by
    rw [Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj slotEquiv.injective,
      Finsupp.weight_apply]
    rfl
  rw [he,unpack_weight,front,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply]
  change _ = v i * (if decide ((if i.val < 21 then 1 else 0 : Fin 2) = 1)
    then wgt p i else 0)
  by_cases hi : i.val < 21 <;> simp [hi]

theorem wgt_pos (p : ℕ) [Fact p.Prime] (i : Fin 42) : 0 < wgt p i :=
  Nat.mul_pos (level_bounds i).1 (pow_pos (Fact.out : p.Prime).pos _)

theorem wgt_le (p : ℕ) [Fact p.Prime] (i : Fin 42) : wgt p i ≤ 21*p^21 :=
  Nat.mul_le_mul (level_bounds i).2
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (level_bounds i).2)

#print axioms unpack_surj
#print axioms unpack_inj
#print axioms wgt_sum
#print axioms wgt_front
#print axioms wgt_le
end
end Buchi.S6.Tail
