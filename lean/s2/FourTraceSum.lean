import FourReversal

open WeierstrassCurve
namespace Buchi.S2
open FourKind
noncomputable section

variable {L : Type} [Field L] [CharZero L] [DecidableEq L]

abbrev traceCurve (L : Type) [Field L] [CharZero L] : Affine L := consecutive.curve⁄L

instance traceCurve_elliptic (L : Type) [Field L] [CharZero L] :
    (traceCurve L).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  norm_num [traceCurve,curve,baseChange,WeierstrassCurve.map,c,e,Δ,b₂,b₄,b₆,b₈]

abbrev traceExtend (L : Type) [Field L] [CharZero L] [DecidableEq L] :
    consecutive.curve.Point →+ (traceCurve L).Point :=
  Affine.Point.baseChange (W' := consecutive.curve) ℚ L

omit [DecidableEq L] in
theorem trace_eq (x y : L) :
    (traceCurve L).Equation x y ↔ y^2 = x*(x+1)*(x+4) := by
  rw [Affine.equation_iff]
  norm_num [traceCurve,curve,baseChange,WeierstrassCurve.map,c,e]
  ring_nf

/-- The geometric input: a positive multiple of the sum of the two
    conjugate images equals an integral multiple of the sign point. -/
def TraceSum (τ : L →+* L) (x y : L) : Prop :=
  ∀ (h : (traceCurve L).Nonsingular x y)
    (h' : (traceCurve L).Nonsingular (τ x) (τ y)),
    ∃ d n : ℤ, 0 < d ∧ d • (Affine.Point.some x y h + Affine.Point.some (τ x) (τ y) h') =
      n • traceExtend L consecutive.signPoint

theorem secant_of_sum (τ : L →+* L) (x y : L) (hne : x ≠ τ x)
    (hc : y^2 = x*(x+1)*(x+4)) (hs : TraceSum τ x y) :
    SecantRelation τ x y := by
  intro m b r hx hz hr hR
  have h : (traceCurve L).Nonsingular x y :=
    Affine.equation_iff_nonsingular.mp ((trace_eq x y).mpr hc)
  have h' : (traceCurve L).Nonsingular (τ x) (τ y) :=
    Affine.equation_iff_nonsingular.mp ((trace_eq _ _).mpr (by simpa [map_ofNat] using congrArg τ hc))
  obtain ⟨d,n,hd,he⟩ := hs h h'
  have hm : (traceCurve L).slope x (τ x) y (τ y) = (m:L) := by
    rw [Affine.slope_of_X_ne hne,div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination hz - hx
  have ha : (traceCurve L).addX x (τ x) m = (r:L) := by
    rw [hr]
    norm_num [Affine.addX,traceCurve,curve,c,e,baseChange,WeierstrassCurve.map]
  have hb : (traceCurve L).addY x (τ x) y m = ((-(m*r+b):ℚ):L) := by
    rw [Affine.addY,Affine.negY,Affine.negAddY,ha]
    norm_num [traceCurve,curve,c,e,baseChange,WeierstrassCurve.map]
    linear_combination hx
  have heq : Affine.Point.some x y h + Affine.Point.some (τ x) (τ y) h' =
      traceExtend L (Affine.Point.mk hR) := by
    rw [Affine.Point.add_of_X_ne hne]
    have hq : (traceCurve L).Nonsingular r ((-(m*r+b):ℚ):L) := by
      rw [← Affine.equation_iff_nonsingular,trace_eq]
      rw [curve_eq] at hR
      change (-(m*r+b))^2 = r*(r+1)*(r+4) at hR
      exact_mod_cast hR
    change _ = Affine.Point.some _ _ hq
    rw [Affine.Point.some.injEq]
    exact ⟨by rw [hm]; exact ha, by rw [hm]; exact hb⟩
  rw [heq] at he
  refine ⟨d,n,hd,?_⟩
  have hi : Function.Injective (traceExtend L) :=
    Affine.Point.map_injective (W' := consecutive.curve) (Algebra.ofId ℚ L)
  apply hi
  rw [map_zsmul, map_zsmul]
  exact he

#print axioms secant_of_sum
end
end Buchi.S2
