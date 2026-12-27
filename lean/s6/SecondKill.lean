import SecondCompose
import SecondRows

open MvPolynomial Buchi.S6.Lattice
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "Poly" => MvPolynomial XY k
local notation "W" => WittVector p Poly
local notation "cutG" => keepBelow k (fun a => a baseG) (squareOrder p)

omit [Fact p.Prime] in
private theorem chart_base (a : Fin 2) (S : W) :
    chartEval k p (planeWitt k p a) S (X baseG) = X (⟨(a,0),show 0 < 22 by decide⟩ : XY) := by
  rw [chart_eval_X]
  change (planeWitt k p a).coeff 0 = _
  erw [planeWitt,aevalIdentityIdentity (dep := depInProof 2 22) (l := a) (by decide : 0 < 22)]
  rfl

/-- Since the chart fixes G₀, cutting before the change is harmless
    as long as the output is cut at the same order. -/
private theorem second_cut (i j : Fin 5) (V : W) (f : Poly)
    (w : (XY →₀ ℕ) → ℕ) (d : ℕ)
    (h : keepBelow k w d ((secondChange k p i j V).comp (squareChange k p i) f) = 0) :
    cutG (keepBelow k w d (secondChange k p i j V (squareTest k p i f))) = 0 := by
  let E := secondChange k p i j V
  let g := squareChange k p i f
  have he : E (X baseG) = X baseG := chart_base k p 0 _
  have hd : X baseG ^ squareOrder p ∣ cutG g - g := by
    rw [← keepBelow_base]
    ext a
    simp only [keepBelow_coeff,coeff_sub,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    split_ifs <;> simp
  have hmap := map_dvd E hd
  rw [map_pow,he,map_sub,← keepBelow_base,map_sub,sub_eq_zero] at hmap
  have hcomm (q : Poly) : cutG (keepBelow k w d q) = keepBelow k w d (cutG q) := by
    ext a
    simp only [keepBelow_coeff]
    split_ifs <;> rfl
  change cutG (keepBelow k w d (E (cutG g))) = 0
  change keepBelow k w d (E g) = 0 at h
  rw [hcomm,hmap,← hcomm,h,map_zero]

variable [CharP k p]

theorem secondLo_kill (hp : 4 < p) (i : Fin 5) (j : {j : Fin 5 // j ≠ i})
    (f : contactSpace k p) (h : lowTest k p j.val f = 0) :
    secondLo k p i j (squareRestricted k p i f) = 0 := by
  refine second_cut k p i j.val (planeWitt k p 1) f (Finsupp.weight (yWeight p))
    (lowOrder p) ?_
  rw [secondChange_low k p hp i j.val j.property.symm,AlgHom.comp_apply,keepBelow_zero]
  exact chart_preserve_low k p 1 _ (yWeight p) (fun z hz => by simp [yWeight,hz,baseWeight])
    _ ((lowTest_zero ..).mp h)

theorem secondSq_kill (hp : 4 < p) (i : Fin 5) (j : {j : Fin 5 // j < i})
    (f : contactSpace k p) (h : squareRestricted k p j.val f = 0) :
    secondSq k p i j (squareRestricted k p i f) = 0 := by
  refine second_cut k p i j.val (planeWitt k p 1 ^ 2) f (fun a => a v0) (squareOrder p) ?_
  rw [secondChange_square k p hp i j.val (ne_of_gt j.property),AlgHom.comp_apply,
    keepBelow_base]
  have hd := map_dvd (chartEval k p (planeWitt k p 1)
    (secondS k p i j.val (planeWitt k p 1 ^ 2))) ((squareTest_zero k p j.val f).mp h)
  rw [map_pow,chart_base] at hd
  exact hd

theorem secondRows_of_minor (hp : 4 < p) (i : Fin 5)
    (hr : TaylorMinor k ((offendingSpace p k).map
        (mixedRows i (secondLo k p i) (secondSq k p i)))
      i (secondCap p) (secondOrd p) (secondPrior p)) :
    SecondRows k p i :=
  ⟨secondLo k p i,secondSq k p i,secondLo_kill k p hp i,secondSq_kill k p hp i,hr⟩

#print axioms secondRows_of_minor
end
end Buchi.S6
