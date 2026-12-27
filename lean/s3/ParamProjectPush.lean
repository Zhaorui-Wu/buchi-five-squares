import FourBranchBoundary

/-! Pushforward identities may be given over the geometric coefficient
field. They descend as soon as the nonzero boundary rows lift. -/

open WeierstrassCurve Buchi.S2 Buchi.S2.FourBranch
namespace Buchi.S3.Param
noncomputable section

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  [DecidableEq K] [DecidableEq L] {P : ι → FourBranch K} {e : L →+* K}

private theorem projected_descend {r : FourKind} {a u v b : Fin 5} {i : ι}
    {p : (r.curveOver K).Point} {w : Fin 5 → L}
    (hp : Projected P (RingHom.id K) r a u v b i p) (hw : Lift P e w i) :
    ∃ q : (r.curveOver L).Point, Projected P e r a u v b i q ∧
      Affine.Point.map (W' := r.curve) e.toRatAlgHom q = p := by
  obtain ⟨X,Y,h,rfl,hX,hY⟩ := hp
  obtain ⟨c,hc,he⟩ := hw
  simp only [RingHom.id_apply] at hX hY
  let x := r.k*(w a/w b)^2
  let y := r.ell*w a*w u*w v/(w b)^3
  have hx : e x = X := by
    rw [hX, he, he, mul_div_mul_left _ _ hc]
    simp [x]
  have hy : e y = Y := by
    rw [hY, he, he, he, he]
    simp only [y, map_div₀, map_mul, map_pow, map_natCast, mul_pow]
    rw [show (r.ell:K)*(c*e (w a))*(c*e (w u))*(c*e (w v)) =
      c^3*(r.ell*e (w a)*e (w u)*e (w v)) by ring, mul_div_mul_left _ _ (pow_ne_zero 3 hc)]
  have hs : (r.curveOver L).Nonsingular x y := by
    apply (r.curve.baseChange_nonsingular e.toRatAlgHom.injective x y).mp
    change (r.curveOver K).Nonsingular (e x) (e y)
    rw [hx,hy]
    exact h
  refine ⟨.some x y hs, ⟨x,y,hs,rfl,hx.trans hX,hy.trans hY⟩, ?_⟩
  rw [Affine.Point.map_some, Affine.Point.some.injEq]
  exact ⟨hx,hy⟩

theorem push_descend [Fintype ι] (hp : PlanePush P (RingHom.id K))
    (hl : ∀ i, mult P i ≠ 0 → ∃ w, Lift P e w i) : PlanePush P e := by
  intro r a u v b hw hn
  obtain ⟨p,hp,hr⟩ := hp r a u v b hw hn
  let F := Affine.Point.map (W' := r.curve) e.toRatAlgHom
  have aux (i : ι) : ∃ q : (r.curveOver L).Point,
      mult P i ≠ 0 → Projected P e r a u v b i q ∧ F q = p i := by
    by_cases hi : mult P i = 0
    · exact ⟨0, fun h => (h hi).elim⟩
    obtain ⟨w,hw'⟩ := hl i hi
    obtain ⟨q,hq⟩ := projected_descend (hp i hi) hw'
    exact ⟨q,fun _ => hq⟩
  choose q hq using aux
  refine ⟨q,fun i hi => (hq i hi).1, ?_⟩
  apply restriction_inj F (Affine.Point.map_injective (W' := r.curve) e.toRatAlgHom)
  have hT : F (fourExtend L r r.signPoint) = fourExtend K r r.signPoint :=
    Affine.Point.map_baseChange (W' := r.curve) e.toRatAlgHom r.signPoint
  have hD : F (∑ i, mult P i • q i) = ∑ i, mult P i • p i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : mult P i = 0
    · simp [hi]
    rw [map_zsmul, (hq i hi).2]
  rwa [hD,hT]

#print axioms push_descend
end
end Buchi.S3.Param
