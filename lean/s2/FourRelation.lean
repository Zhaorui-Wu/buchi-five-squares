import FourOrbit

open WeierstrassCurve Filter Real
namespace Buchi.S2
namespace FourKind

variable {r : FourKind} {P Q : r.curve.Point} {X Y : ℤ × ℤ}

/-- Passing a genuine point relation to the two limits requires no
    height hypothesis on any of the intermediate multiples. -/
theorem Coord.relation (hp : Coord P X) (hq : Coord Q Y) (d n : ℤ) (h : d • P = n • Q) :
    (d:ℝ)^2 * fourHeight X.1 X.2 r.c r.e = (n:ℝ)^2 * fourHeight Y.1 Y.2 r.c r.e := by
  have hd := hp.quadratic d
  rw [h] at hd
  exact tendsto_nhds_unique hd (hq.quadratic n)

theorem sign_infinite (n : ℤ) (hn : n • asymmetric.signPoint = 0) : n = 0 := by
  have h := (signCoord asymmetric).relation (signCoord asymmetric) n 0 (by rw [hn,zero_zsmul])
  change (n:ℝ)^2 * fourHeight 6 1 2 6 = (↑(0:ℤ):ℝ)^2 * fourHeight 6 1 2 6 at h
  simp only [Int.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  have h0 := (mul_eq_zero.mp h).resolve_right fourHeight_six.1.ne'
  exact_mod_cast (eq_zero_of_pow_eq_zero h0)

theorem Coord.sign_bound (hp : Coord P X) (d n : ℤ) (hd : 0 < d)
    (hn : r = asymmetric → |n| ≤ d) (h : d • P = n • r.signPoint) :
    fourHeight X.1 X.2 r.c r.e < log 3 := by
  have he := hp.relation (signCoord r) d n h
  have hd' : (0:ℝ) < (d:ℝ)^2 := by positivity
  apply lt_of_mul_lt_mul_left _ hd'.le
  rw [he]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left r.reference.2 hd')
  by_cases hr : r = asymmetric
  · have hsq : (n:ℝ)^2 ≤ (d:ℝ)^2 := by
      exact_mod_cast sq_le_sq.mpr ((hn hr).trans (le_abs_self d))
    exact mul_le_mul_of_nonneg_right hsq r.reference.1
  · have hz : fourHeight r.k 1 r.c r.e = 0 := by
      cases r with
      | consecutive => exact fourHeight_two
      | symmetric => exact fourHeight_three
      | asymmetric => contradiction
    change (n:ℝ)^2 * fourHeight r.k 1 r.c r.e ≤ _
    rw [hz,mul_zero,mul_zero]

end FourKind

theorem four_project_relation (r : FourKind) (a u v b t : ℚ)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
    (hn : b ≠ 0) (d n : ℤ) (hd : 0 < d) (hnd : r = .asymmetric → |n| ≤ d)
    (he : d • r.project a u v b t hu hv hb hn = n • r.signPoint) : t = 0 := by
  have hp : FourKind.Coord (r.project a u v b t hu hv hb hn) (r.initial a b) :=
    FourKind.ofX rfl (r.x_nonneg a b)
  by_contra ht
  exact (four_height_gap r a u v b t hu hv hb ht).not_gt (hp.sign_bound d n hd hnd he)

#print axioms FourKind.sign_infinite
#print axioms four_project_relation
end Buchi.S2
