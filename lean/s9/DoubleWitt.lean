import JointSlots
import FirstProjection
import ChargeRow

open Polynomial
namespace Buchi.S9
noncomputable section

abbrev PairSlots (K : Type) [CommRing K] (m : ℕ) := Slots (Slots K m) m
abbrev Increments (m : ℕ) := Idx (m+1)
abbrev JetSlots (K : Type) [CommRing K] (m : ℕ) :=
  MvPolynomial (Increments m) (PairSlots K m)

variable (K : Type) [CommRing K] (m p : ℕ)

def pairScale : PairSlots K m →+* (PairSlots K m)[X] :=
  rawScale (rawScale C m p) m p

def rawWt {m : ℕ} (p : ℕ) (i : Increments m) : ℕ := p ^ i.2.val

def pairC : K →+* PairSlots K m :=
  (MvPolynomial.C.comp C).comp (MvPolynomial.C.comp C)

def originSlot (b : Bool) (j : ℕ) : PairSlots K m :=
  if b then coords (Slots K m) m j else MvPolynomial.C (C (coords K m j))

def baseWitt (b : Bool) : WittVector p (JetSlots K m) :=
  WittVector.mk p (fun j => MvPolynomial.C (originSlot K m b j))

def incWitt (b : Bool) : WittVector p (JetSlots K m) :=
  WittVector.mk p (fun j => if hj : j < m+1 then MvPolynomial.X (b, ⟨j,hj⟩) else 0)

variable [Fact p.Prime]

/-- Translate both full Witt vectors, including both base slots. -/
def pairShift : MvPolynomial (Increments m) K →+* JetSlots K m :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (pairC K m))
    (fun i => (baseWitt K m p i.1 + incWitt K m p i.1).coeff i.2.val)

omit [Fact p.Prime] in
theorem origin_scale (b : Bool) (j : ℕ) :
    pairScale K m p (originSlot K m b j) =
      X ^ (p^j) * C (originSlot K m b j) := by
  cases b
  · have hu (u : Slots K m) : pairScale K m p (MvPolynomial.C (C u)) =
        (rawScale C m p u).map (MvPolynomial.C.comp C) := by
      simp only [pairScale, rawScale, MvPolynomial.eval₂Hom_C,
        coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom]
    simp only [originSlot, Bool.false_eq_true, ↓reduceIte, hu, raw_coords,
      Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, RingHom.comp_apply]
  · exact raw_coords _ _ _ _

theorem pair_comm (f : MvPolynomial (Increments m) K) :
    slotScale (pairScale K m p) (rawWt p) (pairShift K m p f) =
      (slotScale C (rawWt p) f).map (pairShift K m p) := by
  let ψ : JetSlots K m →+* (JetSlots K m)[X] :=
    slotScale (pairScale K m p) (rawWt p)
  suffices ψ.comp (pairShift K m p) = (mapRingHom (pairShift K m p)).comp
      (slotScale C (rawWt p)) from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    simp [ψ, slotScale, pairShift, pairC, pairScale, rawScale]
  · intro i
    have h₁ : WittVector.map ψ (baseWitt K m p i.1) =
        Buchi.Witt.scaleSlots p X (WittVector.map C (baseWitt K m p i.1)) := by
      apply WittVector.ext
      intro j
      simp [ψ, slotScale, baseWitt, Buchi.Witt.scaleSlots, origin_scale]
    have h₂ : WittVector.map ψ (incWitt K m p i.1) =
        Buchi.Witt.scaleSlots p X (WittVector.map C (incWitt K m p i.1)) := by
      apply WittVector.ext
      intro j
      by_cases hj : j ≤ m <;>
        simp [ψ, slotScale, incWitt, hj, Buchi.Witt.scaleSlots, rawWt]
    have h₃ : WittVector.map ψ (baseWitt K m p i.1 + incWitt K m p i.1) =
        Buchi.Witt.scaleSlots p X
          (WittVector.map C (baseWitt K m p i.1 + incWitt K m p i.1)) := by
      rw [map_add,h₁,h₂,Buchi.Witt.scale_add,← map_add]
    simp only [RingHom.comp_apply, coe_mapRingHom, pairShift, slotScale,
      MvPolynomial.eval₂Hom_X', Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C]
    exact congrArg (fun v => v.coeff i.2.val) h₃

/-- Raw degree of an actual Witt derivative of f, without any
    generator-by-generator degree hypotheses. -/
theorem pair_degree (f : MvPolynomial (Increments m) K) (d : ℕ)
    (hf : ∀ e ∈ f.support, Finsupp.weight (rawWt p) e ≤ d)
    (e : Increments m →₀ ℕ) :
    (pairScale K m p ((pairShift K m p f).coeff e)).natDegree ≤
      d - Finsupp.weight (rawWt p) e := by
  apply slotScale_coeff_bound
  rw [pair_comm]
  exact natDegree_map_le.trans (slotScale_pure _ _ _ hf)

#print axioms pair_degree
end
end Buchi.S9
