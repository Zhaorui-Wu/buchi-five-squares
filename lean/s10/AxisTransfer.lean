import FirstHomogeneous
import TransferPair
import SurvivalBudget
import Axis

open Polynomial Buchi.S9
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S10

variable {k : Type} [Field k]

/-- Repack the §8 coordinates as distinct variables of the first box. -/
private theorem oldEmbed_ne_zero (H : MvPolynomial XY k) (hn : H ≠ 0) :
    oldEmbed k H ≠ 0 := by
  let ι : XY → Option (Increments 21) := some ∘ slotEquiv
  have hι : Function.Injective ι := Option.some_injective _ |>.comp slotEquiv.injective
  have he : (unpackPair k 21).comp (oldEmbed k) = (MvPolynomial.rename ι).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [unpackPair, oldEmbed, pairC]
    · intro i
      simp only [RingHom.comp_apply, oldEmbed, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
      exact unpack_origin_first k _ _
  intro hz
  apply hn
  apply (MvPolynomial.rename_eq_zero_iff_of_injective H hι).mp
  exact (DFunLike.congr_fun he H).symm.trans
    ((congrArg (unpackPair k 21) hz).trans (map_zero _))

/-- The surviving coordinates lie in the coefficient ring of the second
    positive slots. Extracting the constant coefficient loses nothing. -/
private theorem axis_const (H : MvPolynomial XY k)
    (hs : H ∈ MvPolynomial.supported k {v : XY | v.1.1 = 0 ∨ v.1.2 = 0}) :
    MvPolynomial.C (MvPolynomial.constantCoeff (oldEmbed k H)) = oldEmbed k H := by
  let π : PairSlots k 21 →+* PairSlots k 21 := MvPolynomial.C.comp MvPolynomial.constantCoeff
  change (π.comp (oldEmbed k)) H = oldEmbed k H
  apply MvPolynomial.hom_congr_vars _ _ rfl
  · apply RingHom.ext
    intro a
    simp [π, oldEmbed, pairC]
  · intro i hi _
    simp only [RingHom.comp_apply, oldEmbed, MvPolynomial.eval₂Hom_X']
    rcases MvPolynomial.mem_supported.mp hs hi with h | h
    · have hb : (slotEquiv i).1 = false := by
        change decide (i.1.1 = 1) = false
        rw [h]
        decide
      simp [π, originSlot, hb]
    · have hj : (slotEquiv i).2.val = 0 := h
      cases hb : (slotEquiv i).1 <;> simp [π, originSlot, hj, Buchi.S9.coords]

private theorem axis_mem (p : ℕ) [Fact p.Prime] (f H : MvPolynomial XY k)
    (d : ℕ) (h : H ∈ idealDep p d f) :
    oldEmbed k H ∈ Ideal.span (rawFamily p (MvPolynomial.rename slotEquiv f) (d*p^21)) := by
  have hm := Ideal.mem_map_of_mem (oldEmbed k) h
  unfold idealDep at hm
  rw [Ideal.map_span] at hm
  refine Ideal.span_mono ?_ hm
  rintro _ ⟨_, ⟨I, hI, rfl⟩, rfl⟩
  refine ⟨I.mapDomain slotEquiv, ?_, (oldEmbed_D p I f).symm⟩
  rw [slot_weight]
  exact (Buchi.S8.weightBound (fun i : XY => i.1.2) p (Fact.out : p.Prime).pos I d).mp hI

/-- Transport a one-axis eliminant without changing the normalized charge. -/
theorem axis_witness (p : ℕ) [Fact p.Prime] (f H : MvPolynomial XY k)
    (hn : H ≠ 0) (hs : H ∈ MvPolynomial.supported k {v : XY | v.1.1 = 0 ∨ v.1.2 = 0})
    (d : ℕ) (hm : H ∈ idealDep p d f) :
    ∃ G : (Slots k 21)[X], G ≠ 0 ∧
      MvPolynomial.C G ∈ Ideal.span (rawFamily p (MvPolynomial.rename slotEquiv f) (d*p^21)) := by
  refine ⟨MvPolynomial.constantCoeff (oldEmbed k H), ?_, ?_⟩
  · intro hz
    apply oldEmbed_ne_zero H hn
    rw [← axis_const H hs, hz, map_zero]
  · rw [axis_const H hs]
    exact axis_mem p f H d hm

/-- Eliminate the 21 positive slots of the second vector only. -/
theorem axis_transfer (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R < p)
    [IsAlgClosed k] [CharP k p] (f : MvPolynomial XY k) (hf : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (BuchiS8.gamma * p^21)) :
    ∃ G : (Slots k 21)[X], G ≠ 0 ∧ MvPolynomial.C G ∈ Ideal.span
      (rawFamily p (MvPolynomial.rename slotEquiv f) (42 * BuchiS8.delta₀ * p^21)) := by
  obtain ⟨H, hn, hs, hm⟩ := axis_remove p hp f hf hd
  exact axis_witness p f H hn hs _ hm

#print axioms axis_transfer

end Buchi.S10
