import FourPush
import GermSquare

/-! An explicit local formal parameter at every finite point of a four-root
quotient. Use the ordinate at the three two-torsion points, and the
abscissa elsewhere. -/
open PowerSeries WeierstrassCurve
namespace Buchi.S2.FourKind
noncomputable section
variable {K : Type} [Field K] [CharZero K]

private theorem torsion_series (r : FourKind) (u : K) (hu : u*(u+r.c)*(u+r.e) = 0) :
    ∃ x : K⟦X⟧, x.constantCoeff = u ∧ X^2 = x*(x+(r.c:K⟦X⟧))*(x+(r.e:K⟦X⟧)) := by
  let f : Polynomial K⟦X⟧ := Polynomial.X *
      (Polynomial.X + Polynomial.C (r.c : K⟦X⟧)) *
      (Polynomial.X + Polynomial.C (r.e : K⟦X⟧)) + Polynomial.C (-(X^2))
  let I : Ideal K⟦X⟧ := Ideal.span {X}
  have hm : f.Monic := by
    apply Polynomial.Monic.add_of_left
    · exact (Polynomial.monic_X.mul (Polynomial.monic_X_add_C _)).mul
        (Polynomial.monic_X_add_C _)
    apply lt_of_le_of_lt Polynomial.degree_C_le
    rw [Polynomial.degree_mul,Polynomial.degree_mul,Polynomial.degree_X,
      Polynomial.degree_X_add_C, Polynomial.degree_X_add_C]
    norm_num
  have he : f.eval (C u) ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [f, hu]
  have hd : IsUnit (f.derivative.eval (C u)) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    unfold f
    rw [Polynomial.derivative_add, Polynomial.derivative_C]
    simp [Polynomial.derivative_mul]
    rcases mul_eq_zero.mp hu with h|h
    · rcases mul_eq_zero.mp h with hu'|hu'
      · subst u
        cases r <;> norm_num [c,e]
      · rw [eq_neg_of_add_eq_zero_left hu']
        cases r <;> norm_num [c,e]
    rw [eq_neg_of_add_eq_zero_left h]
    cases r <;> norm_num [c,e]
  obtain ⟨x,hx,hx'⟩ := HenselianRing.is_henselian f hm (C u) he
    (hd.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C, sub_eq_zero] at hx'
  refine ⟨x,hx',?_⟩
  symm
  simpa [Polynomial.IsRoot, f, ← sub_eq_add_neg, sub_eq_zero] using hx

theorem powerPoint (r : FourKind) (p : (r.curveOver K).Point) (hne : p ≠ 0) :
    ∃ x y : K⟦X⟧, y^2 = x*(x+(r.c:K⟦X⟧))*(x+(r.e:K⟦X⟧)) ∧
      (∃ hs : (r.curveOver K).Nonsingular x.constantCoeff y.constantCoeff,
        p = Affine.Point.some _ _ hs) ∧
      (coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0) := by
  rcases p with _ | ⟨u,v,hp⟩
  · exact (hne rfl).elim
  have he : v^2 = u*(u+r.c)*(u+r.e) := by
    have h := hp.1
    rw [Affine.equation_iff] at h
    simp [curveOver,curve] at h
    linear_combination h
  by_cases hv : v = 0
  · subst v
    obtain ⟨x,hx,hxy⟩ := torsion_series r u (by simpa using he.symm)
    refine ⟨x,X,hxy,?_,.inr (by simp)⟩
    rw [hx,constantCoeff_X]
    exact ⟨hp,rfl⟩
  let x := C u + X
  obtain ⟨y,⟨hy,hxy⟩,_⟩ := Buchi.S4.germ_square (x*(x+(r.c:K⟦X⟧))*(x+(r.e:K⟦X⟧))) v hv
    (by simp [x,he])
  refine ⟨x,y,hxy,?_,.inl (by simp [x])⟩
  rw [hy, show x.constantCoeff = u by simp [x]]
  exact ⟨hp,rfl⟩

#print axioms powerPoint
end
end Buchi.S2.FourKind
