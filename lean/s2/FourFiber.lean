import FourPlaneNorm

/-! The normalized roots above the same affine point differ by an even
number of sign changes, including when a coordinate vanishes. -/
open WeierstrassCurve
namespace Buchi.S2.FourKind
open FourContacts
noncomputable section
variable {K : Type} [Field K] [CharZero K] {r : FourKind} {u v w x y U V W : K}

theorem Lift.fiber (h : Lift r u v w x y) (h' : Lift r U V W x y) :
    (U=u ∧ V=v ∧ W=w) ∨ (U=u ∧ V= -v ∧ W= -w) ∨
    (U= -u ∧ V=v ∧ W= -w) ∨ (U= -u ∧ V= -v ∧ W=w) := by
  have h₁ : U^2 = u^2 := mul_left_cancel₀ (show (r.k:K) ≠ 0 by
    cases r <;> norm_num [k]) (h'.hx.symm.trans h.hx)
  have h₂ : V^2 = v^2 := mul_left_cancel₀ (show (r.k:K)+r.c ≠ 0 by
    cases r <;> norm_num [k,c]) (h'.hv.trans h.hv.symm)
  have h₃ : W^2 = w^2 := mul_left_cancel₀ (show (r.k:K)+r.e ≠ 0 by
    cases r <;> norm_num [k,e]) (h'.hw.trans h.hw.symm)
  have hp : U*V*W = u*v*w := by
    apply mul_left_cancel₀ (show (r.ell:K) ≠ 0 by cases r <;> norm_num [ell])
    simpa only [mul_assoc] using h'.hy.symm.trans h.hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with rfl|rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with rfl|rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₃ with rfl|rfl <;> try simp
  all_goals
    simp [neg_mul,mul_neg,CharZero.neg_eq_self_iff,mul_eq_zero] at hp
    rcases hp with (ha|ha)|ha <;> simp [ha]

/-- The signed center in the last-coordinate chart determines the
elliptic point, and conversely lifting to this center characterizes it. -/
theorem center_lift_iff [DecidableEq K] (hs : (r.curveOver K).Nonsingular x y)
    (a b c d : Bool) :
    Affine.Point.some x y hs = parity (fourExtend K r r.signPoint) a b c d ↔
      Lift r (rootSign a (rootSign d 1)) (rootSign b (rootSign d 1))
        (rootSign c (rootSign d 1)) x y := by
  have ht : ∃ h : (r.curveOver K).Nonsingular r.k r.ell,
      fourExtend K r r.signPoint = Affine.Point.some _ _ h := by
    have h := r.curve_eq r.k r.ell |>.mpr (by cases r <;> norm_num [k,ell,FourKind.c,e])
    have hn := Affine.equation_iff_nonsingular.mp h
    have hh : (r.curveOver K).Nonsingular r.k r.ell := by
      have hq : (r.curveOver K).Nonsingular ((r.k:ℚ):K) ((r.ell:ℚ):K) :=
        (r.curve.baseChange_nonsingular (Algebra.ofId ℚ K).injective _ _).mpr hn
      simpa using hq
    refine ⟨hh,?_⟩
    let f := Algebra.ofId ℚ K
    change Affine.Point.some (f (r.k:ℚ)) (f (r.ell:ℚ)) _ = _
    simp [f]
  obtain ⟨ht,ht'⟩ := ht
  rw [ht']
  have hx (A B D : K) (hA : A^2=1) (hB : B^2=1) (hD : D^2=1) :
      Lift r A B D x y ↔ x = r.k ∧ y = r.ell*A*B*D := by
    refine ⟨fun h => ⟨by simpa [hA] using h.hx,h.hy⟩,?_⟩
    rintro ⟨h,h'⟩
    exact ⟨by simp [hA,h],h',by simp [hB,h],by simp [hD,h]⟩
  have hsq (s : Bool) : (rootSign s (rootSign d (1:K)))^2 = 1 := by
    cases s <;> cases d <;> simp [rootSign]
  rw [hx _ _ _ (hsq a) (hsq b) (hsq c)]
  have hy : (r.ell:K) * rootSign a (rootSign d 1) * rootSign b (rootSign d 1) *
      rootSign c (rootSign d 1) = if a ^^ b ^^ c ^^ d then -(r.ell:K) else r.ell := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [rootSign]
  rw [hy,parity]
  split
  · rw [Affine.Point.neg_some,Affine.Point.some.injEq]
    simp [Affine.negY,curveOver,curve]
  · rw [Affine.Point.some.injEq]

#print axioms center_lift_iff
#print axioms Lift.fiber
end
end Buchi.S2.FourKind
