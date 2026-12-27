import RawReindex
import OldShift

open Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S9
noncomputable section

/-- Insert both §8 coordinate vectors into the actual nested slot ring. -/
def oldEmbed (k : Type) [Field k] : MvPolynomial XY k →+* PairSlots k 21 :=
  MvPolynomial.eval₂Hom (pairC k 21)
    (fun i => originSlot k 21 (slotEquiv i).1 (slotEquiv i).2.val)

/-- On the two base slots the ordinary plane presentation has a left
    inverse, so the resulting polynomial cannot vanish identically. -/
theorem oldEmbed_base {k : Type} [Field k] (F : MvPolynomial XY k) (hne : F ≠ 0)
    (hs : F ∈ MvPolynomial.supported k basePair) :
    ∃ G : k[X][X], G ≠ 0 ∧ oldLift k G = oldEmbed k F := by
  let π : MvPolynomial XY k →+* k[X][X] :=
    MvPolynomial.eval₂Hom (C.comp C) fun i => if (slotEquiv i).1 then X else C X
  let ι : k[X][X] →+* MvPolynomial XY k :=
    eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X (slotEquiv.symm (false,0))))
      (MvPolynomial.X (slotEquiv.symm (true,0)))
  have hπ : (ι.comp π) F = RingHom.id _ F := by
    apply MvPolynomial.hom_congr_vars _ _ rfl
    · apply RingHom.ext
      intro r
      simp [π, ι]
    · rintro ⟨⟨j,l⟩,h⟩ hj _
      have hz : l = 0 := MvPolynomial.mem_supported.mp hs hj
      subst l
      simp only [RingHom.comp_apply, π]
      erw [MvPolynomial.eval₂Hom_X']
      fin_cases j
      · change ι (C X) = MvPolynomial.X (slotEquiv.symm (false,0))
        simp [ι]
      · change ι X = MvPolynomial.X (slotEquiv.symm (true,0))
        simp [ι]
  refine ⟨π F, ?_, ?_⟩
  · intro hz
    apply hne
    exact hπ.symm.trans ((congrArg ι hz).trans (map_zero ι))
  · change ((oldLift k).comp π) F = oldEmbed k F
    apply MvPolynomial.hom_congr_vars _ _ rfl
    · apply RingHom.ext
      intro r
      simp [π, oldLift, oldEmbed, pairC]
    · rintro ⟨⟨j,l⟩,h⟩ hj _
      have hz : l = 0 := MvPolynomial.mem_supported.mp hs hj
      subst l
      simp only [RingHom.comp_apply, π, oldEmbed]
      erw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      fin_cases j
      · change oldLift k (C X) = originSlot k 21 false 0
        simp [oldLift, originSlot, coords]
      · change oldLift k X = originSlot k 21 true 0
        simp [oldLift, originSlot, coords]

/-- The §8 weight grading commutes with the nested scaling in §9. -/
theorem oldEmbed_degree (p : ℕ) {k : Type} [Field k] (F : MvPolynomial XY k) {d : ℕ}
    (hd : ExpCardCondition (baseWeight p) F d) :
    (pairScale k 21 p (oldEmbed k F)).natDegree ≤ d := by
  have hc : (pairScale k 21 p).comp (oldEmbed k) =
      (mapRingHom (oldEmbed k)).comp (slotScale C (baseWeight p)) := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      simp [oldEmbed, slotScale, pairScale, rawScale, pairC]
    · intro i
      simp only [oldEmbed, slotScale, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
      exact origin_scale k 21 p _ _
  rw [← RingHom.comp_apply, hc, RingHom.comp_apply, coe_mapRingHom]
  exact natDegree_map_le.trans (slotScale_pure _ _ _ hd)

#print axioms oldEmbed_base
#print axioms oldEmbed_degree
end
end Buchi.S9
