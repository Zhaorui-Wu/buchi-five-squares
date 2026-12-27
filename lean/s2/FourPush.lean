import FourContacts

open WeierstrassCurve
namespace Buchi.S2
open FourKind
noncomputable section

variable {L : Type} [Field L] [CharZero L] [DecidableEq L]

abbrev FourKind.curveOver (r : FourKind) (L : Type) [Field L] [CharZero L] :
    Affine L := r.curve⁄L

abbrev fourExtend (L : Type) [Field L] [CharZero L] [DecidableEq L] (r : FourKind) :
    r.curve.Point →+ (r.curveOver L).Point :=
  Affine.Point.baseChange (W' := r.curve) ℚ L

/-- The geometric contact and restriction hypotheses for the two
    conjugate images, counted with the same positive multiplicity.
    Coincident images are allowed. -/
def PairRestriction (τ : L →+* L) (r : FourKind) (x y : L) : Prop :=
  ∀ (h : (r.curveOver L).Nonsingular x y)
    (h' : (r.curveOver L).Nonsingular (τ x) (τ y)),
    ∃ d : ℤ, 0 < d ∧ FourContacts.Rule (d+d)
      (d • (Affine.Point.some x y h + Affine.Point.some (τ x) (τ y) h'))
      (fourExtend L r r.signPoint)

theorem PairRestriction.trace {τ : L →+* L} {x y : L}
    (hr : PairRestriction τ consecutive x y) : TraceSum τ x y := by
  intro h h'
  obtain ⟨d,hd,hr⟩ := hr h h'
  obtain ⟨n,he,_⟩ := hr.multiple
  exact ⟨d,n,hd,he⟩

theorem PairRestriction.rational {τ : L →+* L} {r : FourKind} {x y : ℚ}
    (hr : PairRestriction τ r (x:L) (y:L)) (hc : r.curve.Equation x y) :
    ∃ d n : ℤ, 0 < d ∧ (r = asymmetric → |n| ≤ d) ∧
      d • Affine.Point.mk hc = n • r.signPoint := by
  have hq : r.curve.Nonsingular x y := Affine.equation_iff_nonsingular.mp hc
  have hs : (r.curveOver L).Nonsingular x y :=
    (r.curve.baseChange_nonsingular (Algebra.ofId ℚ L).injective x y).mpr hq
  have hs' : (r.curveOver L).Nonsingular (τ x) (τ y) := by
    rw [map_ratCast,map_ratCast]
    exact hs
  have hs'' : Affine.Point.some (τ x) (τ y) hs' = Affine.Point.some _ _ hs := by
    rw [Affine.Point.some.injEq]
    exact ⟨map_ratCast _ _,map_ratCast _ _⟩
  obtain ⟨d,hd,hr⟩ := hr hs hs'
  obtain ⟨n,he,hb⟩ := hr.multiple
  have hi : Function.Injective (fourExtend L r) :=
    Affine.Point.map_injective (W' := r.curve) (Algebra.ofId ℚ L)
  refine ⟨d+d,n,by omega,?_,?_⟩
  · intro heq
    apply hb
    intro j hj
    have hz : j • r.signPoint = 0 := hi (by rw [map_zsmul,hj,map_zero])
    subst r
    exact sign_infinite j hz
  · apply hi
    rw [map_zsmul,map_zsmul,add_zsmul]
    rw [hs'',smul_add] at he
    exact he

#print axioms PairRestriction.rational
end
end Buchi.S2
