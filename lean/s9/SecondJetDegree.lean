import VerticalPairShift
import SecondFlatten
import PlaneShift

open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def secondEmbed : (Slots k 21)[X] →+* PairSlots k 21 :=
  MvPolynomial.C.comp (expand _ (p^21)).toRingHom

def verticalEmbed : MvPolynomial Vert k[X][X] →+* PairSlots k 21 :=
  ((secondEmbed k p).comp (mapRingHom (MvPolynomial.rename vertIndex.symm).toRingHom)).comp
    slotsIn

omit [Fact p.Prime] in
theorem verticalEmbed_X (i : Vert) :
    verticalEmbed k p (MvPolynomial.X i) = originSlot k 21 false (i.1.2+1) := by
  have h : i.1.2 < 21 := i.2
  simp [verticalEmbed,secondEmbed,slotsIn,vertIndex,originSlot,coords,h]
  rfl

omit [Fact p.Prime] in
theorem verticalEmbed_C (a : k[X][X]) :
    verticalEmbed k p (MvPolynomial.C a) = planeLift k p a := by
  simp only [verticalEmbed,secondEmbed,slotsIn,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,
    coe_mapRingHom,Polynomial.map_map,planeLift]
  congr 3
  apply RingHom.ext
  intro r
  simp

theorem verticalPair_plane (a : k[X][X]) :
    verticalPairShift k p (planeLift k p a) = MvPolynomial.C (planeLift k p a) := by
  suffices (verticalPairShift k p).comp (planeLift k p) = MvPolynomial.C.comp (planeLift k p)
      from DFunLike.congr_fun this a
  apply Polynomial.ringHom_ext
  · intro r
    simp [verticalPairShift,planeLift]
  · simp [verticalPairShift,planeLift]

private theorem decompose (x : VerticalSlots k) (z : WittVector p (VerticalSlots k)) (j : ℕ) :
    (WittVector.teichmuller p x + WittVector.verschiebung z).coeff (j+1) = z.coeff j := by
  have h (n : ℕ) : (WittVector.teichmuller p x).coeff n = 0 ∨
      (WittVector.verschiebung z).coeff n = 0 := by
    cases n with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero z)
    | succ n => exact Or.inl (WittVector.teichmuller_coeff_pos p x _ (Nat.succ_pos n))
  rw [WittVector.coeff_add_of_disjoint _ _ _ h,
    WittVector.teichmuller_coeff_pos p x _ (Nat.succ_pos j),
    WittVector.verschiebung_coeff_succ,zero_add]

private theorem decompose_sum (x : VerticalSlots k) (z u : WittVector p (VerticalSlots k))
    (j : ℕ) :
    (WittVector.teichmuller p x + WittVector.verschiebung z +
      WittVector.verschiebung u).coeff (j+1) = (z+u).coeff j := by
  have he : WittVector.teichmuller p x + WittVector.verschiebung z +
      WittVector.verschiebung u =
      WittVector.teichmuller p x + WittVector.verschiebung (z + u) :=
    (add_assoc _ _ _).trans (congrArg (WittVector.teichmuller p x + ·)
      (map_add WittVector.verschiebung z u).symm)
  exact (congrArg (fun y => y.coeff (j+1)) he).trans (decompose k p x _ j)

/-- Compatibility of the one-vector translation in §8 with addition
    of a zero-base increment on the full pair. -/
theorem verticalPair_bind (f : MvPolynomial Vert k[X][X]) :
    verticalPairShift k p (verticalEmbed k p f) =
      MvPolynomial.map (verticalEmbed k p) (isRelPrimeBind p (depInProof 1 21) k[X][X] f) := by
  let φ := MvPolynomial.map (σ := Vert) (verticalEmbed k p)
  let x : VerticalSlots k := MvPolynomial.C (originSlot k 21 false 0)
  let Z : WittVector p (VerticalSlots k) := WittVector.map φ (WittVector.map (MvPolynomial.C (σ := Vert))
    (aevalIdentity p (depInProof 1 21) k[X][X] 0))
  have hZ : verticalOrigin k p = WittVector.teichmuller p x + WittVector.verschiebung Z := by
    apply WittVector.ext
    intro j
    cases j with
    | zero =>
      rw [WittVector.add_coeff_zero,WittVector.teichmuller_coeff_zero,
        WittVector.verschiebung_coeff_zero,add_zero]
      rfl
    | succ j =>
      rw [decompose]
      by_cases h : j < 21
      · have hj : j < depInProof 1 21 0 := h
        simp [Z,φ,verticalOrigin,aevalIdentity,hj]
        exact (verticalEmbed_X k p ⟨(0,j),hj⟩).symm
      · have hj : ¬ j < depInProof 1 21 0 := h
        simp [Z,φ,verticalOrigin,aevalIdentity,hj,originSlot,coords]
  have hI : WittVector.map φ
      (aevalIdentity p (depInProof 1 21) (MvPolynomial Vert k[X][X]) 0) =
      aevalIdentity p (depInProof 1 21) (PairSlots k 21) 0 := by
    apply WittVector.ext
    intro j
    by_cases h : j < depInProof 1 21 0 <;> simp [φ,aevalIdentity,h]
    exact MvPolynomial.map_X _ _
  suffices (verticalPairShift k p).comp (verticalEmbed k p) =
      φ.comp (isRelPrimeBind p (depInProof 1 21) k[X][X]).toRingHom
      from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [verticalEmbed_C,verticalPair_plane,isRelPrimeBind,ev,φ,MvPolynomial.algebraMap_eq]
  · intro i
    have h : i.1.2 < 21 := i.2
    have h0 : i.1.1 = 0 := Subsingleton.elim _ _
    simp only [RingHom.comp_apply,verticalEmbed_X,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,isRelPrimeBind, ev,MvPolynomial.aeval_X,Pi.add_apply,Pt.map,h0]
    rw [verticalPair_first k p _ h,hZ,verticalInc]
    refine (decompose_sum k p x Z _ i.1.2).trans ?_
    have hsum : WittVector.map φ (WittVector.map (MvPolynomial.C (σ := Vert))
        (aevalIdentity p (depInProof 1 21) k[X][X] 0) +
        aevalIdentity p (depInProof 1 21) (MvPolynomial Vert k[X][X]) 0) =
        Z + aevalIdentity p (depInProof 1 21) (PairSlots k 21) 0 := by
      rw [map_add,hI]
    exact congrArg (fun z => z.coeff i.1.2) hsum.symm

theorem secondVertical_embed (f : (Slots k 21)[X]) (I : Vert →₀ ℕ) :
    secondEmbed k p (secondVertical p I f) =
      (verticalPairShift k p (secondEmbed k p f)).coeff I := by
  let g := slotsOut (f.map (toVert k))
  have he : (MvPolynomial.rename vertIndex.symm).toRingHom.comp (toVert k) = RingHom.id _ :=
    RingHom.ext (MvPolynomial.rename_leftInverse vertIndex.left_inv)
  have hg : verticalEmbed k p g = secondEmbed k p f := by
    simp only [verticalEmbed,g,RingHom.comp_apply,slotsIn_out,coe_mapRingHom,
      Polynomial.map_map,he,Polynomial.map_id]
  rw [← hg,verticalPair_bind,MvPolynomial.coeff_map]
  rfl

theorem secondVertical_degree (f : (Slots k 21)[X]) (d : ℕ)
    (hf : (secondScale k p f).natDegree ≤ d) (I : Vert →₀ ℕ) :
    (secondScale k p (secondVertical p I f)).natDegree ≤
      d - Finsupp.weight (slotWeight p) I := by
  change (pairScale k 21 p (secondEmbed k p _)).natDegree ≤ _
  rw [secondVertical_embed]
  exact verticalPair_degree k p _ _ hf I

theorem secondBase_degree (f : (Slots k 21)[X]) (d : ℕ)
    (hf : (secondScale k p f).natDegree ≤ d) (j : ℕ) :
    (secondScale k p ((secondBaseShift p k f).coeff j)).natDegree ≤ d - j := by
  have h := (shift_degree _ _ (xPair_comm k p)
    (MvPolynomial.C (expand _ (p^21) f)) d hf).term j
  rw [xPair_second_expand,coeff_map] at h
  exact h

/-- The combined lift loses the vertical weight and the base order,
    without charging the degree for the inseparable thickening twice. -/
theorem SecondJetInput.lift_degree {k E J : Type} [Field k] [Field E] [Algebra k E]
    {p : ℕ} [Fact p.Prime] {x v : E} {G : (Slots k 21)[X]}
    (s : SecondJetInput p x v G J) (d : ℕ)
    (hG : (secondScale k p G).natDegree ≤ d) (i : J) :
    (secondScale k p (s.lift i)).natDegree ≤
      d - Finsupp.weight (slotWeight p) (s.I i) - s.j i :=
  secondBase_degree k p _ _ (secondVertical_degree k p G d hG (s.I i)) (s.j i)

#print axioms SecondJetInput.lift_degree

end
end Buchi.S9
