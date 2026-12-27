import WittScale
import WittJet
import Joint

open Polynomial
namespace Buchi.S9
noncomputable section
variable {R : Type} [CommRing R] (ρ : R →+* R[X]) (m p : ℕ) [Fact p.Prime]

/-- Scale x and Z by the supplied coefficient-ring grading ρ;
    y by z, positive Witt coordinate i by z^(p^i). -/
def rawScale : Slots R m →+* (Slots R m)[X] :=
  MvPolynomial.eval₂Hom
    (eval₂RingHom ((mapRingHom (MvPolynomial.C.comp C)).comp ρ)
      (X * C (MvPolynomial.C X)))
    (fun i => X^(p^(i.val+1)) * C (MvPolynomial.X i))

omit [Fact p.Prime] in
theorem raw_coords (i : ℕ) :
    rawScale ρ m p (coords R m i) = X^(p^i) * C (coords R m i) := by
  cases i with
  | zero => simp [coords, rawScale]
  | succ j =>
    by_cases h : j < m
    · simp [coords, h, rawScale]
    · simp [coords, h]

theorem shifted_scale (j : ℕ) :
    joint (rawScale ρ m p) ((shifted R m p).coeff j) =
      X^(p^j) * C ((shifted R m p).coeff j) := by
  let a := WittVector.mk p (fun i => C (coords R m i))
  let ψ := joint (rawScale ρ m p)
  have hA : WittVector.map ψ a = Buchi.Witt.scaleSlots p X (WittVector.map C a) := by
    ext i
    simp only [a, WittVector.map_coeff, Buchi.Witt.scaleSlots, WittVector.coeff_mk]
    have hc (r : Slots R m) : ψ (C r) = (rawScale ρ m p r).map C := by simp [ψ, joint]
    rw [hc, raw_coords, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  have hT : WittVector.map ψ (WittVector.teichmuller p X) =
      Buchi.Witt.scaleSlots p X (WittVector.map C (WittVector.teichmuller p X)) := by
    rw [Buchi.Witt.scale_eq, WittVector.map_teichmuller, WittVector.map_teichmuller, ← map_mul]
    simp [ψ, joint]
  have hh : WittVector.map ψ (shifted R m p) =
      Buchi.Witt.scaleSlots p X (WittVector.map C (shifted R m p)) := by
    unfold shifted
    rw [map_add, hA, hT, Buchi.Witt.scale_add, ← map_add]
  exact congrArg (fun v => v.coeff j) hh

theorem witt_comm (f : Slots R m) :
    joint (rawScale ρ m p) (wittShift R m p f) =
      (rawScale ρ m p f).map (wittShift R m p) := by
  suffices h : (joint (rawScale ρ m p)).comp (wittShift R m p) =
      (mapRingHom (wittShift R m p)).comp (rawScale ρ m p) from DFunLike.congr_fun h f
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, coe_mapRingHom]
      have h0 (z : R) : wittShift R m p (MvPolynomial.C (C z)) = C (MvPolynomial.C (C z)) := by
        simp [wittShift]
      rw [h0]
      have hc (u : Slots R m) : joint (rawScale ρ m p) (C u) = (rawScale ρ m p u).map C :=
        by simp [joint]
      rw [hc]
      have hr : rawScale ρ m p (MvPolynomial.C (C r)) = (ρ r).map (MvPolynomial.C.comp C) :=
        by simp [rawScale]
      rw [hr, Polynomial.map_map, Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro z
      exact (h0 z).symm
    · simp only [RingHom.comp_apply, coe_mapRingHom]
      have hx : wittShift R m p (MvPolynomial.C X) = (shifted R m p).coeff 0 := by
        simp [wittShift]
      rw [hx, shifted_scale]
      simp [rawScale, hx]
  · intro i
    simp only [RingHom.comp_apply, coe_mapRingHom, shiftPositive, shifted_scale]
    simp [rawScale, shiftPositive]

theorem witt_degree (f : Slots R m) (d : ℕ) (hd : (rawScale ρ m p f).natDegree ≤ d) :
    Fits (rawScale ρ m p) d (wittShift R m p f) :=
  shift_degree _ _ (witt_comm ρ m p) _ _ hd

#print axioms witt_degree
end
end Buchi.S9
