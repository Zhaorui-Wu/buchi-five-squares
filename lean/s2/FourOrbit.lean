import FourDoublePoint
import FourQuadratic

open WeierstrassCurve Filter
open scoped Topology
namespace Buchi.S2.FourKind

variable {r : FourKind} {P : r.curve.Point}

private theorem cast_reduction (a g : ℤ) (hg : 0 < g) (hd : g ∣ a) :
    ((a / g : ℤ):ℚ) = (a:ℚ) / g := by
  apply (eq_div_iff (by exact_mod_cast hg.ne' : (g:ℚ) ≠ 0)).mpr
  rw [← Int.cast_mul, Int.ediv_mul_cancel hd]

theorem Coord.double {X : ℤ × ℤ} (h : Coord P X) :
    Coord (P+P) (fourDouble r.c r.e X) := by
  obtain ⟨hg,h₁,h₂,hcop,_⟩ := fourDup_reduced X.1 X.2 r.c r.e
    h.left h.right h.cop r.parameters
  let U := num X.1 X.2 r.c r.e
  let V := den X.1 X.2 r.c r.e
  let g : ℤ := Int.gcd U V
  obtain ⟨m,hm,hx,hy⟩ := h.rep
  obtain ⟨t,ht,ht₀,ht₁⟩ := xRep_double P
  have hg' : (g:ℚ) ≠ 0 := by exact_mod_cast (show 0 < g from hg).ne'
  refine ⟨h₁,h₂,hcop,m^4*t/g,by positivity,?_,?_⟩
  · change ((U/g:ℤ):ℚ) = _
    rw [cast_reduction _ _ hg (Int.gcd_dvd_left U V),div_mul_eq_mul_div,
      mul_assoc,ht₀]
    apply congrArg (· / (g:ℚ))
    unfold U num
    push_cast
    rw [hx,hy]
    ring
  · change ((V/g:ℤ):ℚ) = _
    rw [cast_reduction _ _ hg (Int.gcd_dvd_right U V),div_mul_eq_mul_div,
      mul_assoc,ht₁]
    apply congrArg (· / (g:ℚ))
    unfold V den
    push_cast
    rw [hx,hy]
    ring

theorem Coord.iterate {X : ℤ × ℤ} (h : Coord P X) (n : ℕ) :
    Coord ((2^n:ℕ) • P) ((fourDouble r.c r.e)^[n] X) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_smul, two_smul, Function.iterate_succ_apply']
    exact ih.double

theorem Coord.tendsto {X : ℤ × ℤ} (h : Coord P X) :
    Tendsto (fun n : ℕ => ((2^n:ℕ) • P).naiveHeight / 4^n) atTop
      (𝓝 (fourHeight X.1 X.2 r.c r.e)) := by
  apply (fourHeight_tendsto X.1 X.2 r.c r.e h.left h.right h.cop r.parameters).congr'
  filter_upwards with n
  exact congrArg (· / (4:ℝ)^n) (h.iterate n).naive_eq.symm

/-- Apply the approximate parallelogram law only after identifying the
    project's integer duplication limit with the rational group height. -/
theorem Coord.quadratic {X : ℤ × ℤ} (h : Coord P X) (d : ℤ) :
    Tendsto (fun n : ℕ => ((2^n:ℕ) • (d • P)).naiveHeight / 4^n) atTop
      (𝓝 ((d:ℝ)^2 * fourHeight X.1 X.2 r.c r.e)) :=
  four_quadratic Affine.Point.naiveHeight (Affine.approx_parallelogram_law r.curve)
    P d _ h.tendsto

#print axioms Coord.quadratic
end Buchi.S2.FourKind
