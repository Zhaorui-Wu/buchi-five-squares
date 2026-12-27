import ActualDegree
import ApplySeven
import VerticalPairShift

open Polynomial Buchi.S9
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S11
noncomputable section

variable (K : Type) [Field K] {ι : Type} (x y : ι)
local notation "𝒮" => idealMvPowerSeries K (fun _ : ι => 22)

/-- Insert the two Witt vectors into the chosen labels of the ambient slots.
    The first label is the false axis, the second the true axis. -/
def labelMap : PairSlots K 21 →+* 𝒮 :=
  let z (a : ι) (j : Fin 22) : 𝒮 := MvPolynomial.X ⟨(a,j.val),j.isLt⟩
  let φ : Slots K 21 →+* 𝒮 := MvPolynomial.eval₂Hom
    (eval₂RingHom MvPolynomial.C (z x 0)) (fun i => z x i.succ)
  MvPolynomial.eval₂Hom (eval₂RingHom φ (z y 0)) (fun i => z y i.succ)

theorem labelMap_slot (b : Bool) (j : Fin 22) :
    labelMap K x y (originSlot K 21 b j.val) =
      MvPolynomial.X ⟨((if b then y else x),j.val),j.isLt⟩ := by
  obtain ⟨j,hj⟩ := j
  cases j with
  | zero => cases b <;> simp [labelMap,originSlot,coords]
  | succ j => cases b <;> simp [labelMap,originSlot,coords,show j < 21 by omega]

variable (p : ℕ)

theorem labelMap_scale (v : PairSlots K 21) :
    actualScale K ι p 21 (labelMap K x y v) =
      (pairScale K 21 p v).map (labelMap K x y) := by
  suffices (actualScale K ι p 21).comp (labelMap K x y) =
      (mapRingHom (labelMap K x y)).comp (pairScale K 21 p) from DFunLike.congr_fun this v
  apply pair_ext
  · intro c
    simp [pairC,pairScale,rawScale,labelMap]
  · intro b j hj
    rw [RingHom.comp_apply,RingHom.comp_apply,coe_mapRingHom,origin_scale,
      Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      labelMap_slot K x y b ⟨j,Nat.lt_succ_of_le hj⟩]
    exact actualScale_X (K := K) (ι := ι) p 21
      ⟨((if b then y else x),j),Nat.lt_succ_of_le hj⟩

theorem labelMap_degree (v : PairSlots K 21) :
    (actualScale K ι p 21 (labelMap K x y v)).natDegree ≤ (pairScale K 21 p v).natDegree := by
  rw [labelMap_scale]
  exact natDegree_map_le

theorem labelMap_const (t : K) :
    labelMap K x y (poweredPlane K p (C (C t))) = algebraMap K 𝒮 t := by
  simp [poweredPlane,planeLift,labelMap,MvPolynomial.algebraMap_eq]

theorem labelMap_x :
    labelMap K x y (poweredPlane K p (C X)) =
      MvPolynomial.X ⟨(x,0),Nat.zero_lt_succ 21⟩ ^ (p^21) := by
  simp [poweredPlane,planeLift,labelMap]

theorem labelMap_y :
    labelMap K x y (poweredPlane K p X) =
      MvPolynomial.X ⟨(y,0),Nat.zero_lt_succ 21⟩ ^ (p^21) := by
  simp [poweredPlane,planeLift,labelMap]

#print axioms labelMap_degree
#print axioms labelMap_const
#print axioms labelMap_x
#print axioms labelMap_y
end
end Buchi.S11
