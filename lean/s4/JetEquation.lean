import PoleCharts

open Polynomial AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "τ" => HahnSeries.ofPowerSeries ℤ AA
variable {E : IntermediateField ℚ AA} {K D : Type} [Field K] [Algebra E K]
  [Field D] [Algebra AA D] {n m r s : ℕ}
  {q : valuationSubringInProof AA D} {Δ : Polynomial E} {φ : K →ₐ[E] AA}

namespace Window.NF.RR

/-- A formal solution of the local monic equation in the row's own
    coefficient field, before truncation or coefficient height estimates. -/
def Row.LocalEquation (b : Row K) (p : Fin n → Polynomial E) : Prop :=
  b.ordinate^n + ∑ i : Fin n, Polynomial.aeval (PowerSeries.X^b.e)
    (localPlane p b.origin i) * b.ordinate^i.val = 0

private theorem local_coefficient {a : D} (b : Row K) (φ : K →ₐ[E] AA)
    (ι : D →ₐ[AA] LaurentSeries AA)
    (hx : τ (b.extend φ.toRingHom).abscissa = τ (b.extend φ.toRingHom).scale * ι a)
    (p : Fin n → Polynomial E) (i : Fin n)
    (hp : ((p i).map E.val.toRingHom).natDegree ≤ n-i.val) :
    τ (PowerSeries.map φ.toRingHom
      (Polynomial.aeval (PowerSeries.X^b.e) (localPlane p b.origin i))) =
      τ (b.extend φ.toRingHom).scale ^ (n-i.val) *
        ι (Polynomial.aeval a ((p i).map E.val.toRingHom)) := by
  have hφ : φ.toRingHom.comp (algebraMap E K) = E.val.toRingHom :=
    RingHom.ext fun c => φ.commutes c
  have hmap : (algebraMap AA (PowerSeries AA)).comp φ.toRingHom =
      (PowerSeries.map φ.toRingHom).comp (algebraMap K (PowerSeries K)) := by
    ext c : 1
    simp
  rw [map_aeval_eq_aeval_map hmap,map_pow,PowerSeries.map_X]
  cases ho : b.origin with
  | none =>
    simp only [Row.extend,Row.abscissa,Row.scale,ho,Option.map_none,Option.elim_none,
      map_one] at hx
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hi : ι a⁻¹ = τ (PowerSeries.X^b.e) := by
      rw [map_inv₀,← eq_inv_of_mul_eq_one_left hx.symm]
    simp only [Row.extend,Row.scale,ho,Option.map_none,Option.elim_none,localPlane,
      ← reflect_map,Polynomial.map_map,hφ]
    have hr := germ_eval_series ι (reflect (n-i.val) ((p i).map E.val.toRingHom)) hi
    rw [reverse_eval ha _ hp,map_mul,map_pow,hi] at hr
    exact hr.symm
  | some α =>
    simp only [Row.extend,Row.abscissa,Row.scale,ho,Option.map_some,Option.elim_some,
      map_one,one_mul] at hx
    simp only [Row.extend,Row.scale,ho,Option.map_some,Option.elim_some,localPlane,
      Polynomial.map_taylor,Polynomial.map_map,hφ,map_one,one_pow,one_mul]
    rw [germ_eval_series ι _ hx.symm,taylor_apply,aeval_def,eval₂_comp,
      eval₂_add,eval₂_X,eval₂_C,add_comm]
    rfl

/-- Both local coordinates satisfy the normalized equation over K.
    Only the two germ identities are needed from the realization. -/
theorem Row.Realized.localEquation {b : Row K} {a y : D}
    (hb : b.Realized φ a y q r m s Δ) (p : Fin n → Polynomial E)
    (hp : ∀ i, ((p i).map E.val.toRingHom).natDegree ≤ n-i.val)
    (hr : y^n + ∑ i : Fin n, Polynomial.aeval a ((p i).map E.val.toRingHom) * y^i.val = 0) :
    b.LocalEquation p := by
  obtain ⟨_,ι,_,hx,hy,_⟩ := hb
  change τ (PowerSeries.map φ.toRingHom b.ordinate) =
    τ (b.extend φ.toRingHom).scale * ι y at hy
  unfold Row.LocalEquation
  apply PowerSeries.map_injective φ.toRingHom φ.injective
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simp only [map_zero,map_add,map_pow,map_mul,map_sum,hy]
  have h := congrArg (fun z => τ (b.extend φ.toRingHom).scale ^ n * ι z) hr
  simp only [map_zero,map_add,map_pow,map_mul,map_sum,mul_add,Finset.mul_sum,mul_zero] at h
  rw [mul_pow]
  convert h using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [local_coefficient b φ ι hx p i (hp i),mul_pow,mul_mul_mul_comm,
    ← pow_add,Nat.sub_add_cancel i.isLt.le]

end Window.NF.RR

open Window Window.NF Window.NF.RR
variable [submoduleInProof_4 AA D] {P : MvPolynomial (Fin 2) ℤ}
    {x z : ℤ} {u v : D} {b : Row K}

/-- The exact local equation for every realized row of the original plane. -/
theorem PointedPlane.jetEquation (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree)
    (hb : b.Realized φ v ((planeA P:D)*u) q r m s Δ) :
    b.LocalEquation (scaledOver E (planeA P) (planeQ P)) := by
  apply hb.localEquation
  · intro i
    rw [scaledOver_map]
    exact scaledDegrees _ (planeQ_degree P ht) i
  · simp_rw [scaledOver_map]
    exact scaledRelation (planeQ P) (h.power ht).2.1 (planeEquation P u v ht h.generic)

#print axioms PointedPlane.jetEquation
end
end Buchi.S4
