import Mathlib
/-! A degree-certified zero-cycle criterion in a Weierstrass coordinate ring.
The strict filtration argument admits coincident points of arbitrary multiplicity. -/

open WeierstrassCurve WeierstrassCurve.Affine Polynomial Module
open scoped nonZeroDivisors
noncomputable section
namespace Buchi.S2.PlaneBalance

variable {K : Type} [Field K] {W : Affine K}

def pointIdeal : W.Point → Ideal W.CoordinateRing
  | .zero => 1
  | .some x y _ => CoordinateRing.XYIdeal W x (C y)

abbrev Frac (W : Affine K) := FractionalIdeal W.CoordinateRing⁰ W.FunctionField

def pointUnit : W.Point → (Frac W)ˣ
  | .zero => 1
  | .some _ _ h => CoordinateRing.XYIdeal' (W := W) h

theorem coe_pointIdeal (p : W.Point) :
    (pointIdeal p : Frac W) = ↑(pointUnit p) := by
  cases p
  · simp [pointIdeal, pointUnit, Ideal.one_eq_top]
  · rfl

theorem proper {p : W.Point} (h : p ≠ 0) : pointIdeal p ≠ 1 := by
  rcases p with (_ | ⟨x,y,hp⟩)
  · exact (h rfl).elim
  change CoordinateRing.XYIdeal W x (C y) ≠ 1
  have he := CoordinateRing.quotientXYIdealEquiv (W' := W) hp.1
  intro htop
  have hh : (0 : W.CoordinateRing ⧸ CoordinateRing.XYIdeal W x (C y)) = 1 := by
    rw [htop,Ideal.one_eq_top]
    exact Subsingleton.elim _ _
  exact zero_ne_one (by simpa using congrArg he hh : (0 : K) = 1)

def places (D : Multiset W.Point) := (D.map pointIdeal).prod

theorem coe_places (D : Multiset W.Point) :
    (places D : Frac W) = ↑(D.map pointUnit).prod := by
  induction D using Multiset.induction_on with
  | empty => simp [places, Ideal.one_eq_top]
  | cons p D ih =>
    simp only [places, Multiset.map_cons, Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      coe_pointIdeal, Units.val_mul]
    rw [← ih]
    rfl

theorem strict {p : W.Point} (hp : p ≠ 0) (D : Multiset W.Point) :
    places (p ::ₘ D) < places D := by
  have eq : places (p ::ₘ D) = pointIdeal p * places D := by simp [places]
  rw [eq]
  refine lt_of_le_of_ne Ideal.mul_le_right ?_
  intro h
  apply proper hp
  apply (FractionalIdeal.coeIdeal_inj (K := W.FunctionField)).mp
  have H := congrArg (FractionalIdeal.coeIdealHom W.CoordinateRing⁰ W.FunctionField) h
  rw [map_mul, FractionalIdeal.coeIdealHom_apply, FractionalIdeal.coeIdealHom_apply,
    coe_places] at H
  apply (D.map pointUnit).prod.isUnit.mul_left_inj.mp
  simpa [Ideal.one_eq_top] using H

theorem finiteQ (I : Ideal W.CoordinateRing) (hI : I ≠ ⊥) :
    FiniteDimensional K (W.CoordinateRing ⧸ I) :=
  (Ideal.quotientEquivDirectSum K (CoordinateRing.basis W) hI).symm.finiteDimensional

theorem rank_strict {I J : Ideal W.CoordinateRing} (hI : I ≠ ⊥) (hlt : I < J) :
    finrank K (W.CoordinateRing ⧸ J) < finrank K (W.CoordinateRing ⧸ I) := by
  letI := finiteQ I hI
  letI := finiteQ J (bot_lt_iff_ne_bot.mp (bot_le.trans_lt hlt))
  let g := (Ideal.Quotient.factorₐ K hlt.le).toLinearMap
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hlt.le
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective hg) ?_
  intro eq
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq.symm).mpr hg
  apply hlt.not_ge
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply inj
  rw [map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx

theorem rank_places (D : Multiset W.Point) (h : 0 ∉ D) (hn : places D ≠ ⊥) :
    D.card ≤ finrank K (W.CoordinateRing ⧸ places D) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons p D ih =>
    have hlt := strict (p := p) (fun hz => h (by simp [hz])) D
    have hr := ih (fun hz => h (Multiset.mem_cons_of_mem hz))
      (bot_lt_iff_ne_bot.mp (bot_le.trans_lt hlt))
    rw [Multiset.card_cons]
    exact lt_of_le_of_lt hr (rank_strict hn hlt)

theorem principal (D : Multiset W.Point) (h : 0 ∉ D) (f : W.CoordinateRing)
    (hf : f ≠ 0) (hm : f ∈ places D) (hd : (Algebra.norm K[X] f).natDegree ≤ D.card) :
    places D = Ideal.span {f} := by
  have hi := (Ideal.span_singleton_le_iff_mem (places D)).mpr hm
  have hn := Ideal.span_singleton_eq_bot.not.mpr hf
  by_contra hn'
  have hr := rank_strict hn (lt_of_le_of_ne hi (Ne.symm hn'))
  rw [finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hf] at hr
  exact (not_lt_of_ge ((hd.trans (rank_places D h
    (bot_lt_iff_ne_bot.mp ((bot_lt_iff_ne_bot.mpr hn).trans_le hi)))))) hr

variable [DecidableEq K]

theorem class_places (D : Multiset W.Point) :
    Point.toClass D.sum = Additive.ofMul (ClassGroup.mk W.FunctionField (D.map pointUnit).prod) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons p D ih =>
    rw [Multiset.sum_cons, map_add, ih, Multiset.map_cons, Multiset.prod_cons, map_mul,
      ofMul_mul]
    congr 1
    cases p
    · simp [pointUnit]
    · rfl

theorem balanced (D : Multiset W.Point) (h : 0 ∉ D) (f : W.CoordinateRing)
    (hf : f ≠ 0) (hm : f ∈ places D) (hd : (Algebra.norm K[X] f).natDegree ≤ D.card) :
    D.sum = 0 := by
  apply (Point.toClass_eq_zero _).mp
  rw [class_places, (ClassGroup.mk_eq_one_of_coe_ideal (coe_places D).symm).mpr
    ⟨f,hf,principal D h f hf hm hd⟩]
  rfl
#print axioms balanced
end Buchi.S2.PlaneBalance
