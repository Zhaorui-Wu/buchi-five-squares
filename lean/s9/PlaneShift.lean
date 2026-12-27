import RestoreBudget
import TaylorBridge
import Covariance
import SecondJetShift

open Polynomial
namespace Buchi.S9
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

/-- Add the Teichmüller increment to the first vector; y and W stay fixed. -/
def xPairShift : PairSlots k 21 →+* (PairSlots k 21)[X] :=
  MvPolynomial.eval₂Hom ((mapRingHom MvPolynomial.C).comp (secondBaseShift p k))
    (fun i => C (MvPolynomial.X i))

theorem xPair_first (f : Slots k 21) :
    xPairShift k p (MvPolynomial.C (C f)) =
      (wittShift k 21 p f).map (MvPolynomial.C.comp C) := by
  simp [xPairShift, secondBaseShift, Polynomial.map_map]

/-- The action before and after substituting v = y^P agrees exactly. -/
theorem xPair_second_expand (f : (Slots k 21)[X]) :
    xPairShift k p (MvPolynomial.C (expand _ (p^21) f)) =
      (secondBaseShift p k f).map (MvPolynomial.C.comp (expand _ (p^21)).toRingHom) := by
  let ι := (MvPolynomial.C : (Slots k 21)[X] →+* PairSlots k 21).comp
    (expand _ (p^21)).toRingHom
  suffices (xPairShift k p).comp ι = (mapRingHom ι).comp (secondBaseShift p k) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext
  · intro z
    simp [ι, secondBaseShift, xPair_first, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro a
    simp
  · simp [ι, xPairShift, secondBaseShift]

theorem xPair_C (f : k[X]) :
    xPairShift k p (planeLift k p (C f)) = (yShift f).map ((planeLift k p).comp C) := by
  simp [planeLift, xPair_first, shiftBase, yShift, Polynomial.map_map]
  congr 2
  apply RingHom.ext
  intro z
  simp

theorem xPair_X :
    xPairShift k p (planeLift k p X) = C (planeLift k p X) := by
  simp [planeLift, xPairShift, secondBaseShift]

omit [Fact p.Prime] in
theorem planeLift_x_degree :
    (pairScale k 21 p (planeLift k p (C X))).natDegree ≤ 1 := by
  simp [planeLift, pairScale, rawScale]

private theorem joint_map {A B : Type} [CommRing A] [CommRing B]
    (σ : A →+* A[X]) (ρ : B →+* B[X]) (ι : A →+* B)
    (h : ∀ a, ρ (ι a) = (σ a).map ι) (f : A[X]) :
    joint ρ (f.map ι) = (joint σ f).map (mapRingHom ι) := by
  suffices (joint ρ).comp (mapRingHom ι) = (mapRingHom (mapRingHom ι)).comp (joint σ) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext
  · intro a
    simp [joint, h, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro z
    simp
  · simp [joint]

theorem xPair_comm (f : PairSlots k 21) :
    joint (pairScale k 21 p) (xPairShift k p f) =
      (pairScale k 21 p f).map (xPairShift k p) := by
  let ι : Slots k 21 →+* PairSlots k 21 := MvPolynomial.C.comp C
  have hs (z : Slots k 21) : pairScale k 21 p (ι z) = (rawScale C 21 p z).map ι := by
    simp only [ι, pairScale, rawScale, MvPolynomial.eval₂Hom_C, coe_eval₂RingHom,
      eval₂_C, RingHom.comp_apply, coe_mapRingHom]
  have ht (z : Slots k 21) : xPairShift k p (ι z) = (wittShift k 21 p z).map ι :=
    xPair_first k p z
  suffices (joint (pairScale k 21 p)).comp (xPairShift k p) =
      (mapRingHom (xPairShift k p)).comp (pairScale k 21 p) from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro z
      change joint (pairScale k 21 p) (xPairShift k p (ι z)) =
        (pairScale k 21 p (ι z)).map (xPairShift k p)
      rw [ht, hs, joint_map _ _ ι hs, witt_comm, Polynomial.map_map, Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro a
      exact (ht a).symm
    · simp [xPairShift, secondBaseShift, joint, pairScale, rawScale]
  · intro j
    simp [xPairShift, joint, pairScale, rawScale]

#print axioms xPair_second_expand
#print axioms xPair_comm
#print axioms xPair_C
#print axioms xPair_X
#print axioms planeLift_x_degree

end
end Buchi.S9
