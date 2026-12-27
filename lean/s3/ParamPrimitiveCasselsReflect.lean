import ParamPrimitiveCasselsApprox

namespace Buchi.S3.Param.SmallZero

def pair (A : Mat) (x y : Vec) := ∑ i, ∑ j, A i j * x i * y j
def mix (a b : ℤ) (x y : Vec) : Vec := fun i => a*x i - b*y i

variable (A : Mat)
def polar (x y : Vec) := pair A x y + pair A y x
def reflect (x y : Vec) := mix (pair A y y) (polar A x y) x y

theorem left (a b : ℤ) (x y z : Vec) :
    pair A (mix a b x y) z = a*pair A x z - b*pair A y z := by
  simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold mix; ring

theorem right (a b : ℤ) (x y z : Vec) :
    pair A z (mix a b x y) = a*pair A z x - b*pair A z y := by
  simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold mix; ring

variable {A} {x y : Vec}

theorem reflect_zero (hx : pair A x x = 0) :
    pair A (reflect A x y) (reflect A x y) = 0 := by
  rw [reflect, left, right, right, hx]
  unfold polar
  ring

theorem reflect_scale (hx : pair A x x = 0) (m k : ℤ) (i : Fin 3) :
    m^2 * reflect A x y i = reflect A x (mix m k y x) i := by
  unfold reflect polar
  simp only [left, right, hx]
  unfold mix
  ring

theorem reflect_ne (hx : x ≠ 0) (hy : pair A y y ≠ 0) : reflect A x y ≠ 0 := by
  intro h
  have hz : polar A (reflect A x y) y = -(polar A x y * pair A y y) := by
    unfold polar reflect
    rw [left, right]
    unfold polar
    ring
  have hb : polar A x y = 0 := by
    rw [h, show polar A 0 y = 0 by simp [polar,pair], eq_comm, neg_eq_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right hy
  apply hx
  funext i
  have he := congrFun h i
  simpa only [reflect, mix, hb, zero_mul, sub_zero, Pi.zero_apply, mul_eq_zero, hy,
    false_or] using he

end Buchi.S3.Param.SmallZero
