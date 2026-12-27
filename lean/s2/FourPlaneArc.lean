import PlaneJet
import FourPush

/-! Affine arc evaluation on the three four-index elliptic targets. -/
open WeierstrassCurve WeierstrassCurve.Affine PowerSeries
namespace Buchi.S2.PlaneBalance
open FourKind
noncomputable section

variable {K : Type} [Field K] [CharZero K] {r : FourKind} {x y : K⟦X⟧}

theorem arc_zero (r : FourKind) (x y : K⟦X⟧) (hxy : y^2 = x * (x + r.c) * (x + r.e)) :
    (r.curveOver K).polynomial.eval₂ (Polynomial.aeval x).toRingHom y = 0 := by
  simp [Affine.polynomial,curveOver,curve,Polynomial.eval₂_sub,Polynomial.eval₂_add,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow]
  linear_combination hxy

def arc (r : FourKind) (x y : K⟦X⟧) (hxy : y^2 = x * (x + r.c) * (x + r.e)) :
    (r.curveOver K).CoordinateRing →ₐ[K] K⟦X⟧ :=
  AdjoinRoot.liftAlgHom _ (Polynomial.aeval x) y (arc_zero r x y hxy)

variable (hxy : y^2 = x * (x + r.c) * (x + r.e))

theorem arc_mk (p : Polynomial (Polynomial K)) :
    arc r x y hxy (CoordinateRing.mk (r.curveOver K) p) =
      p.eval₂ (Polynomial.aeval x).toRingHom y := rfl

theorem arc_eval (p q : Polynomial K) :
    arc r x y hxy (p • (1 : (r.curveOver K).CoordinateRing) +
      q • CoordinateRing.mk (r.curveOver K) Polynomial.X) =
      Polynomial.aeval x p + Polynomial.aeval x q * y := by
  rw [CoordinateRing.smul,CoordinateRing.smul,map_add,map_mul,map_mul,map_one,
    arc_mk,arc_mk,arc_mk,Polynomial.eval₂_C,Polynomial.eval₂_C,Polynomial.eval₂_X,mul_one]
  rfl

theorem arc_x (a : K) :
    arc r x y hxy (CoordinateRing.XClass (r.curveOver K) a) = x - C a := by
  rw [CoordinateRing.XClass,arc_mk,Polynomial.eval₂_C]
  change Polynomial.aeval x _ = _
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

theorem arc_y (b : K) :
    arc r x y hxy (CoordinateRing.YClass (r.curveOver K) (Polynomial.C b)) = y - C b := by
  rw [CoordinateRing.YClass,arc_mk,Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C]
  change y - Polynomial.aeval x _ = _
  rw [Polynomial.aeval_C]
  rfl

theorem arc_center (h : (r.curveOver K).Nonsingular x.constantCoeff y.constantCoeff) :
    ∀ z ∈ pointIdeal (Affine.Point.some _ _ h), (arc r x y hxy z).constantCoeff = 0 := by
  suffices pointIdeal (Affine.Point.some _ _ h) ≤
      RingHom.ker (PowerSeries.constantCoeff.comp (arc r x y hxy).toRingHom) from
    fun z hz => this hz
  rw [pointIdeal, CoordinateRing.XYIdeal, Ideal.span_le]
  intro z hz
  rcases hz with (rfl | hz)
  · simp [RingHom.mem_ker, arc_x]
  rcases Set.mem_singleton_iff.mp hz with rfl
  simp [RingHom.mem_ker, arc_y]

omit [CharZero K] in
theorem centered_order {a : K⟦X⟧} (h : coeff 1 a ≠ 0) :
    (a - C a.constantCoeff).order = 1 := by
  rw [← Nat.cast_one (R := ℕ∞), order_eq_nat]
  refine ⟨by simp [h],?_⟩
  intro i hi
  have : i = 0 := by omega
  simp [this]

theorem arc_smooth (h : (r.curveOver K).Nonsingular x.constantCoeff y.constantCoeff)
    (ht : coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0) :
    ∃ z ∈ pointIdeal (Affine.Point.some _ _ h), (arc r x y hxy z).order = 1 := by
  rw [pointIdeal,CoordinateRing.XYIdeal]
  rcases ht with ht|ht
  · refine ⟨CoordinateRing.XClass _ x.constantCoeff, Ideal.subset_span (by simp), ?_⟩
    rw [arc_x]
    exact centered_order ht
  refine ⟨CoordinateRing.YClass _ (Polynomial.C y.constantCoeff), Ideal.subset_span (by simp), ?_⟩
  rw [arc_y]
  exact centered_order ht

#print axioms arc_smooth

variable {ι : Type} [Fintype ι] [DecidableEq K] [DecidableEq (r.curveOver K).Point]

theorem mem_of_orders (k : ℕ) {T : (r.curveOver K).Point} (ht : T ≠ 0)
    (n : ι → ℕ) (q : ι → (r.curveOver K).Point) (hq : ∀ i, q i ≠ 0)
    (A B : Polynomial K)
    (h : ∀ p ∈ insert T (Finset.univ.image q), p ≠ 0 → ∃ x y : K⟦X⟧,
      y^2 = x * (x + r.c) * (x + r.e) ∧
      (∃ hs : (r.curveOver K).Nonsingular x.constantCoeff y.constantCoeff,
        p = Affine.Point.some _ _ hs) ∧
      (coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0) ∧
      (weight k T n q p : ℕ∞) ≤ (Polynomial.aeval x A + Polynomial.aeval x B * y).order) :
    A • (1 : (r.curveOver K).CoordinateRing) + B • CoordinateRing.mk (r.curveOver K) Polynomial.X
      ∈ pointIdeal T ^ k * ∏ i, pointIdeal (q i) ^ n i := by
  apply mem_of_jets k ht n q hq
  intro p hp
  have hn : p ≠ 0 := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hq i
  obtain ⟨x,y,hxy,⟨hs,rfl⟩,hu,ho⟩ := h p hp hn
  refine ⟨(arc r x y hxy).toRingHom,arc_center hxy hs,arc_smooth hxy hs hu,?_⟩
  rw [← arc_eval hxy A B] at ho
  exact ho

#print axioms mem_of_orders
end
end Buchi.S2.PlaneBalance
