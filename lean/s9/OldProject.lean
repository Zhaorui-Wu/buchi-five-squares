import OldShift
import OldYResidue
import RestoreFinal

open Polynomial
namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

/-- Project onto the top y residue using the actual Witt shift. -/
theorem old_y_bounded (G : k[X][X]) (hG : G ≠ 0) {s : Set (PairSlots k 21)}
    {d : ℕ} (h : oldLift k G ∈ bounded (pairScale k 21 p) s d) :
    ∃ V : k[X][X], V ≠ 0 ∧ planeLift k p V ∈ bounded (pairScale k 21 p)
      (derived (oldYShift k p) s (P₉-1)) (P₉+d) := by
  obtain ⟨j,hj,V,hV,he⟩ := old_y_residue p G hG
  let e := P₉-1-j
  have he' : (pairScale k 21 p (oldLift k X ^ e)).natDegree ≤ P₉ := by
    rw [map_pow]
    exact (natDegree_pow_le_of_le e (oldY_degree k p)).trans
      (by rw [mul_one]; exact (Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hA := shift_bounded (oldYShift k p) (oldY_comm k p) s (P₉-1) P₉ _
    (shift_degree _ _ (oldY_comm k p) _ _ he') h
  refine ⟨V,hV,?_⟩
  rw [← map_mul, ← map_pow, ← map_mul, oldY_eval, coeff_map, yShift_coeff,
    show e = P₉-1-j from rfl, he] at hA
  simpa only [oldLift,planeLift,RingHom.comp_apply,coe_mapRingHom,map_expand,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using hA

/-- Two top-coefficient projectors put the nonzero output on P-th powers
with at most 2P additional degree. -/
theorem old_project (G : k[X][X]) (hG : G ≠ 0) {s : Set (PairSlots k 21)}
    {d : ℕ} (h : oldLift k G ∈ bounded (pairScale k 21 p) s (d*P₉)) :
    ∃ B : k[X][X], B ≠ 0 ∧ (∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ d+2) ∧
      planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p)
        (derived (xPairShift k p) (derived (oldYShift k p) s (P₉-1)) (P₉-1))
        ((d+2)*P₉) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨V,hV,hY⟩ := old_y_bounded p G hG h
  have h0 : ¬ curveStar P₉ (0 : k[X][X]) ∣ V := by simpa [curveStar] using hV
  obtain ⟨i,hi,hb⟩ := exists_xResidue (pow_pos hp 21) 0 V h0
  have hn : xResidue P₉ i V ≠ 0 := fun hz => hb (hz.symm ▸ dvd_zero _)
  have hX := xResidue_bounded p 21 i hi V (planeLift k p)
    (pairScale k 21 p) (xPairShift k p) (xPair_comm k p) (xPair_C k p)
    (xPair_X k p) (planeLift_x_degree k p) hY
  have hd : P₉-1-i+(P₉+d*P₉) ≤ (d+2)*P₉ := by rw [Nat.add_mul]; omega
  have hB := bounded_weaken (Set.Subset.refl _) hd hX
  exact ⟨_,hn,planeLift_degree_back p hp _ _ (bounded_degree _ _ _ hB),hB⟩

#print axioms old_project
#print axioms old_y_bounded
end
end Buchi.S9
