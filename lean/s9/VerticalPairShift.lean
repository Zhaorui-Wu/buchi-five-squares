import SecondJetLift

open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

abbrev VerticalSlots (k : Type) [Field k] := MvPolynomial Vert (PairSlots k 21)

def verticalOrigin : WittVector p (VerticalSlots k) :=
  WittVector.mk p fun j => MvPolynomial.C (originSlot k 21 false j)

def verticalInc : WittVector p (VerticalSlots k) :=
  WittVector.verschiebung (aevalIdentity p (depInProof 1 21) (PairSlots k 21) 0)

/-- Add V(ξ) to the entire first Witt vector and leave the second one fixed. -/
def verticalPairShift : PairSlots k 21 →+* VerticalSlots k :=
  let T : Slots k 21 →+* VerticalSlots k :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (MvPolynomial.C.comp (C.comp MvPolynomial.C)))
      (fun i => (verticalOrigin k p + verticalInc k p).coeff (i.val+1))
  MvPolynomial.eval₂Hom
    (eval₂RingHom T (MvPolynomial.C (MvPolynomial.C X)))
    (fun i => MvPolynomial.C (MvPolynomial.X i))

theorem verticalPair_first (j : ℕ) (hj : j ≤ 21) :
    verticalPairShift k p (originSlot k 21 false j) =
      (verticalOrigin k p + verticalInc k p).coeff j := by
  cases j with
  | zero =>
    rw [WittVector.add_coeff_zero,verticalInc,WittVector.verschiebung_coeff_zero,add_zero]
    simp [verticalOrigin,verticalPairShift,originSlot,coords]
  | succ j =>
    simp [verticalPairShift,originSlot,coords,show j < 21 by omega]

theorem verticalPair_second (j : ℕ) :
    verticalPairShift k p (originSlot k 21 true j) =
      MvPolynomial.C (originSlot k 21 true j) := by
  cases j with
  | zero => simp [verticalPairShift,originSlot,coords]
  | succ j =>
    by_cases h : j < 21 <;> simp [verticalPairShift,originSlot,coords,h]

theorem verticalPair_ground (c : k) :
    verticalPairShift k p (pairC k 21 c) = MvPolynomial.C (pairC k 21 c) := by
  simp [verticalPairShift,pairC]

theorem pair_ext {R : Type} [CommRing R] (f g : PairSlots k 21 →+* R)
    (hc : ∀ c, f (pairC k 21 c) = g (pairC k 21 c))
    (hs : ∀ b j, j ≤ 21 → f (originSlot k 21 b j) = g (originSlot k 21 b j)) :
    f = g := by
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro u
      suffices (f.comp MvPolynomial.C).comp C = (g.comp MvPolynomial.C).comp C
          from DFunLike.congr_fun this u
      apply MvPolynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext
        · exact hc
        · exact hs false 0 (by decide)
      · intro i
        simpa [originSlot, coords, i.isLt] using hs false (i.val+1) i.isLt
    · exact hs true 0 (by decide)
  · intro i
    simpa [originSlot, coords, i.isLt] using hs true (i.val+1) i.isLt

theorem verticalPair_comm (f : PairSlots k 21) :
    slotScale (pairScale k 21 p) (slotWeight p) (verticalPairShift k p f) =
      (pairScale k 21 p f).map (verticalPairShift k p) := by
  let ψ := slotScale (pairScale k 21 p) (slotWeight p)
  have hC (b : Bool) (j : ℕ) :
      ψ (MvPolynomial.C (originSlot k 21 b j)) =
        X ^ (p^j) * C (MvPolynomial.C (originSlot k 21 b j)) := by
    simp [ψ,slotScale,origin_scale]
  have hZ : WittVector.map ψ (verticalOrigin k p) =
      Buchi.Witt.scaleSlots p X (WittVector.map C (verticalOrigin k p)) := by
    apply WittVector.ext
    intro j
    exact hC false j
  have hI : WittVector.map ψ (verticalInc k p) =
      Buchi.Witt.scaleSlots p X (WittVector.map C (verticalInc k p)) := by
    apply WittVector.ext
    intro j
    cases j with
    | zero =>
      simp [verticalInc,WittVector.verschiebung_coeff_zero,Buchi.Witt.scaleSlots]
    | succ j =>
      by_cases h : j < depInProof 1 21 0 <;>
        simp [verticalInc, WittVector.verschiebung_coeff_succ, aevalIdentity,
          Buchi.Witt.scaleSlots,h,ψ,slotScale,slotWeight]
      exact MvPolynomial.eval₂_X _ _ _
  have hsum : WittVector.map ψ (verticalOrigin k p + verticalInc k p) =
      Buchi.Witt.scaleSlots p X
        (WittVector.map C (verticalOrigin k p + verticalInc k p)) := by
    rw [map_add,hZ,hI,Buchi.Witt.scale_add,← map_add]
  suffices ψ.comp (verticalPairShift k p) =
      (mapRingHom (verticalPairShift k p)).comp (pairScale k 21 p)
      from DFunLike.congr_fun this f
  apply pair_ext
  · intro a
    have h : pairScale k 21 p (pairC k 21 a) = C (pairC k 21 a) := by
      simp [pairScale,pairC,rawScale]
    simp [ψ,slotScale,verticalPair_ground,h]
  · intro b j hj
    simp only [RingHom.comp_apply,coe_mapRingHom,origin_scale,Polynomial.map_mul,
      Polynomial.map_pow,map_X,map_C]
    cases b with
    | false =>
      rw [verticalPair_first k p j hj]
      exact congrArg (fun z => z.coeff j) hsum
    | true =>
      rw [verticalPair_second]
      exact hC true j

theorem verticalPair_degree (f : PairSlots k 21) (d : ℕ)
    (hf : (pairScale k 21 p f).natDegree ≤ d) (I : Vert →₀ ℕ) :
    (pairScale k 21 p ((verticalPairShift k p f).coeff I)).natDegree ≤
      d - Finsupp.weight (slotWeight p) I := by
  apply slotScale_coeff_bound
  rw [verticalPair_comm]
  exact natDegree_map_le.trans hf

#print axioms verticalPair_degree
end
end Buchi.S9
