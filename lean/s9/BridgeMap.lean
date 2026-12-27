import Mathlib
open Polynomial
namespace Buchi.S9
noncomputable section

variable {σ A K : Type*} [CommRing A] [CommRing K]

/-- The external variables are the positive slots of the first vector.
    In the input the last indeterminate is v, in the output it is
    absorbed into the coefficient ring A[v]. -/
def slotsOut : (MvPolynomial σ A)[X] →+* MvPolynomial σ A[X] :=
  eval₂RingHom (MvPolynomial.map C) (MvPolynomial.C X)

def slotsIn : MvPolynomial σ A[X] →+* (MvPolynomial σ A)[X] :=
  MvPolynomial.eval₂Hom (mapRingHom MvPolynomial.C) (fun i => C (MvPolynomial.X i))

theorem slotsIn_out (G : (MvPolynomial σ A)[X]) : slotsIn (slotsOut G) = G := by
  suffices slotsIn.comp (slotsOut (σ := σ) (A := A)) = RingHom.id _ from
    DFunLike.congr_fun this G
  apply Polynomial.ringHom_ext
  · intro f
    simp only [RingHom.comp_apply, slotsOut, coe_eval₂RingHom, eval₂_C, RingHom.id_apply]
    suffices slotsIn.comp (MvPolynomial.map C) = (C : MvPolynomial σ A →+* _) from
      DFunLike.congr_fun this f
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      simp [slotsIn]
    · intro i
      simp [slotsIn]
  · simp [slotsOut,slotsIn]

/-- Evaluate the base coordinates while retaining all the positive slots. -/
def curveValue (α : A →+* K) (v : K) :
    (MvPolynomial σ A)[X] →+* MvPolynomial σ K :=
  eval₂RingHom (MvPolynomial.map α) (MvPolynomial.C v)

theorem curveValue_eq (α : A →+* K) (v : K) (G : (MvPolynomial σ A)[X]) :
    curveValue α v G = MvPolynomial.map (eval₂RingHom α v) (slotsOut G) := by
  suffices curveValue (σ := σ) α v = (MvPolynomial.map (eval₂RingHom α v)).comp slotsOut
    from DFunLike.congr_fun this G
  apply Polynomial.ringHom_ext
  · intro f
    simp only [curveValue, slotsOut, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C,
      MvPolynomial.map_map]
    rw [eval₂RingHom_comp_C]
  · simp [curveValue,slotsOut]

/-- The full lifted witness survives evaluation at the generic point
    of the curve. Divisibility is coefficientwise in the free slots. -/
theorem curveValue_ne_zero (α : A →+* K) (v : K) (c : A[X])
    (hker : ∀ f : A[X], eval₂RingHom α v f = 0 ↔ c ∣ f)
    (G : (MvPolynomial σ A)[X]) (hn : ¬ c.map MvPolynomial.C ∣ G) :
    curveValue α v G ≠ 0 := by
  rw [curveValue_eq]
  intro hz
  have hd := (MvPolynomial.C_dvd_iff_map_hom_eq_zero _ c hker (slotsOut G)).mpr hz
  obtain ⟨H,hH⟩ := hd
  have he := congrArg slotsIn hH
  rw [slotsIn_out, map_mul] at he
  exact hn ⟨slotsIn H, by simpa [slotsIn] using he⟩

theorem curveValue_expand (α : A →+* K) (z : K) (P : ℕ) (G : (MvPolynomial σ A)[X]) :
    curveValue α z (expand _ P G) = curveValue α (z^P) G := by
  suffices (curveValue (σ := σ) α z).comp (expand _ P).toRingHom =
      curveValue α (z^P) from DFunLike.congr_fun this G
  apply Polynomial.ringHom_ext
  · intro f
    simp [curveValue]
  · simp [curveValue]

#print axioms curveValue_ne_zero
end
end Buchi.S9
