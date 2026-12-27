import ParamWindow

/-! Passing from a homogeneous integral parametrization to the affine
chart. A degree ≥ 3 condition on projected poles excludes all rational
parameter poles, in particular [1:0], and forces the chosen denominator
in the ratio of ordinates to be nonzero at every pole. -/

open Polynomial Buchi.S4 Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param

abbrev Binary := MvPolynomial (Fin 2) ℤ
def affine (P : Binary) : ℤ[X] := MvPolynomial.aeval ![X,1] P
variable {a : ℕ} {P : Binary} {M : ℝ}

theorem back (hP : P.IsHomogeneous a) : (affine P).homogenize a = P :=
  homogenize_eq_of_isHomogeneous hP rfl

theorem affineDegree (hP : P.IsHomogeneous a) : (affine P).natDegree ≤ a := by
  unfold affine
  rw [P.as_sum, MvPolynomial.aeval_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have h := (MvPolynomial.le_totalDegree hm).trans hP.totalDegree_le
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, ← C_eq_algebraMap]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))

theorem affineCoeff (hP : P.IsHomogeneous a) (hc : coeffLogSup P ≤ M) (i : ℕ) :
    |((affine P).coeff i:ℝ)| ≤ Real.exp M := by
  by_cases hi : i ≤ a
  · let m : Fin 2 →₀ ℕ := fun₀ | 0 => i | 1 => a-i
    have he : P.coeff m = (affine P).coeff i := by
      have h := coeff_homogenize (affine P) a m
      rw [back hP] at h
      simpa [m, Nat.add_sub_of_le hi] using h
    rw [← he]
    have h := (coeffHeight_le P m).trans hc
    rw [MvPolynomial.coeff_map, algebraMap_int_eq, eq_intCast, integralLogHeight,
      Real.log_le_iff_le_exp (by positivity), Nat.cast_max] at h
    have he' := (le_max_left _ _).trans h
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at he'
    exact he'
  rw [coeff_eq_zero_of_natDegree_lt ((affineDegree hP).trans_lt (not_le.mp hi))]
  simpa using (Real.exp_pos M).le

theorem atInfinity (hP : P.IsHomogeneous a) :
    MvPolynomial.eval ![1,0] P = (affine P).coeff a := by
  have h := point_sum a 1 0 (affine P)
  unfold point at h
  rw [back hP, Finset.sum_eq_single_of_mem a (by simp)] at h
  · simpa using h
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [zero_pow (by omega : a-i ≠ 0), mul_zero]

local notation "K₀" => AlgebraicNumbers

def Boundary (W U V : Binary) : Prop :=
  ∀ x y : K₀, x ≠ 0 ∨ y ≠ 0 → MvPolynomial.aeval ![x,y] W = 0 →
    3 ≤ (minpoly ℚ (MvPolynomial.aeval ![x,y] U / MvPolynomial.aeval ![x,y] V)).natDegree

private lemma rationalValue (P : Binary) :
    MvPolynomial.aeval (![1,0] : Fin 2 → K₀) P =
      algebraMap ℚ K₀ (algebraMap ℤ ℚ (MvPolynomial.eval ![1,0] P)) := by
  rw [← IsScalarTower.algebraMap_apply ℤ ℚ K₀, MvPolynomial.eval₂_comp,
    show algebraMap ℤ K₀ ∘ ![1,0] = ![1,0] by funext i; fin_cases i <;> simp]
  rfl

variable {W U V : Binary}

theorem degreeAtPole (hW : W.IsHomogeneous a) (hb : Boundary W U V) :
    (affine W).natDegree = a := by
  apply le_antisymm (affineDegree hW)
  by_contra! hh
  have he : MvPolynomial.aeval (![1,0] : Fin 2 → K₀) W = 0 := by
    rw [rationalValue, atInfinity hW, coeff_eq_zero_of_natDegree_lt hh, map_zero, map_zero]
  have h := hb 1 0 (.inl one_ne_zero) he
  rw [rationalValue U, rationalValue V, ← map_div₀, minpoly.eq_X_sub_C,
    natDegree_X_sub_C] at h
  omega

private lemma value_one (hP : P.IsHomogeneous a) (x : K₀) :
    MvPolynomial.aeval ![x,1] P = aeval x (affine P) := by
  have h := aeval_homogenize_of_eq_one (affineDegree hP) ![x,1] rfl
  rw [back hP] at h
  exact h

theorem affineBoundary (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a)
    (hV : V.IsHomogeneous a) (hb : Boundary W U V)
    (x : K₀) (hx : aeval x (affine W) = 0) :
    3 ≤ (minpoly ℚ (aeval x (affine U) / aeval x (affine V))).natDegree := by
  rw [← value_one hU, ← value_one hV]
  exact hb x 1 (.inr one_ne_zero) ((value_one hW x).trans hx)

/-- Both branches of §3 at once from the output of the normalization
step. No root, factor, auxiliary linear combination or determinant need
be given; only the original boundary condition on the parametrization. -/
theorem homogeneousWindow
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    {H : ℕ} {x z r s : ℤ}
    (ha : 0 < a) (ha' : a ≤ B) (hW : W.IsHomogeneous a)
    (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a)
    (hb : Boundary W U V)
    (cw : coeffLogSup W ≤ (B:ℝ)^47 * L (Real.log H))
    (cu : coeffLogSup U ≤ (B:ℝ)^47 * L (Real.log H))
    (cv : coeffLogSup V ≤ (B:ℝ)^47 * L (Real.log H))
    (hrs : IsCoprime r s) (h0 : MvPolynomial.eval ![r,s] W ≠ 0)
    (hx : x * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] U)
    (hz : z * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] V)
    (hH : (H:ℤ) ≤ z) : H < tower 216 := by
  have hw := degreeAtPole hW hb
  have hn : 0 < ((affine W).map (algebraMap ℤ K₀)).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℤ K₀).injective_int, hw]
    exact ha
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hn).ne'
  have he : aeval α (affine W) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hα
  have hd := affineBoundary hW hU hV hb
  refine parameterWindow abc mit ha' hw (affineDegree hU) (affineDegree hV) ?_ he
    (hd α he) (affineCoeff hW cw) (affineCoeff hU cu) (affineCoeff hV cv)
    hrs ?_ (x := x) ?_ ?_ hH
  · intro t ht
    right
    intro ht'
    have hh := hd t ht
    rw [ht', div_zero, minpoly.zero, natDegree_X] at hh
    omega
  · simpa only [point, back hW] using h0
  · simpa only [point, back hW, back hU] using hx
  · simpa only [point, back hW, back hV] using hz

#print axioms homogeneousWindow
end Buchi.S3.Param
