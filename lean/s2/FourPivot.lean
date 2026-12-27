import FourOver

/-! Coordinates of the pencil centre over the signed elliptic point. -/
namespace Buchi.S2.FourKind
open FourContacts FourBranch WeierstrassCurve
noncomputable section

theorem pivot_parity (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (r : FourKind) (a b c d : Bool) :
    ∃ u v w : K, pivot a b c d u v w ∧
      Over r u v w (parity (fourExtend K r r.signPoint) a b c d) := by
  let s (i : Bool) := rootSign i (rootSign d (1 : K))
  have hh (i : Bool) : rootSign i (s i) = rootSign d 1 := by cases i <;> simp [s,rootSign]
  have hs (i : Bool) : s i ^ 2 = 1 := by cases i <;> cases d <;> simp [s,rootSign]
  have hp : s a * s b * s c = if a ^^ b ^^ c ^^ d then -1 else 1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [s,rootSign]
  refine ⟨s a,s b,s c,⟨hh a,hh b,hh c⟩,?_⟩
  let f := Algebra.ofId ℚ K
  have hq : r.curve.Nonsingular r.k r.ell :=
    Affine.equation_iff_nonsingular.mp ((r.curve_eq _ _).mpr
      (by cases r <;> norm_num [k,ell,FourKind.c,e]))
  have hK := (r.curve.baseChange_nonsingular f.injective r.k r.ell).mpr hq
  have he : fourExtend K r r.signPoint = Affine.Point.some _ _ hK := rfl
  rw [he,parity]
  by_cases ht : (a ^^ b ^^ c ^^ d) = true
  · rw [ite_eq_left ht] at hp ⊢
    rw [Affine.Point.neg_some]
    refine ⟨_,_,_,rfl,?_,?_,?_,?_⟩
    · simp [f,hs]
    · rw [mul_assoc (r.ell:K) (s a),mul_assoc (r.ell:K),hp]
      simp [f,Affine.negY,curve]
    · simp [f,hs]
    · simp [f,hs]
  · rw [ite_eq_right ht] at hp ⊢
    refine ⟨_,_,_,rfl,?_,?_,?_,?_⟩
    · simp [f,hs]
    · rw [mul_assoc (r.ell:K) (s a),mul_assoc (r.ell:K),hp]
      simp [f]
    · simp [f,hs]
    · simp [f,hs]

theorem pivot_over (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (r : FourKind) (a b c d : Mark) :
    ∃ u v w : K, pivot a.2 b.2 c.2 d.2 u v w ∧
      Over r u v w (signed (fourExtend K r r.signPoint) a b c d) :=
  pivot_parity K r a.2 b.2 c.2 d.2

#print axioms pivot_over
end
end Buchi.S2.FourKind
