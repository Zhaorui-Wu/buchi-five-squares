import Mathlib

/-! Formal expansion at a principal rational place. No completeness
of the local ring is needed, since every coefficient is obtained by
finitely many applications of division after removing the residue. -/

namespace Buchi.S4
open PowerSeries
variable {k R : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]

private theorem uniform_tail (π : R) (ρ : R →ₐ[k] k)
    (hπ : π ≠ 0) (hρ : ρ π = 0)
    (hs : ∀ x : R, ∃ y : R, x = algebraMap k R (ρ x) + π*y) :
    ∃ T : R → R, T π = 1 ∧ (∀ c, T (algebraMap k R c) = 0) ∧
      (∀ x y, T (x+y) = T x + T y) ∧
      (∀ c x, T (algebraMap k R c * x) = algebraMap k R c * T x) ∧
      ∀ x y, T (x*y) = T x * y + algebraMap k R (ρ x) * T y := by
  choose T h using hs
  have unique (x y : R) (he : x = algebraMap k R (ρ x) + π*y) : T x = y :=
    mul_left_cancel₀ hπ (add_left_cancel ((h x).symm.trans he))
  have hc (c : k) : ρ (algebraMap k R c) = c := ρ.commutes c
  refine ⟨T, unique π 1 (by simp [hρ]),fun c => unique _ _ (by simp [hc]),?_,?_,?_⟩
  · intro x y
    apply unique
    rw [map_add,map_add]
    linear_combination h x + h y
  · intro c x
    apply unique
    rw [map_mul,hc,map_mul]
    linear_combination algebraMap k R c * (h x)
  · intro x y
    apply unique
    rw [map_mul,map_mul]
    linear_combination y * (h x) + algebraMap k R (ρ x) * (h y)

theorem uniformExpansion (π : R) (ρ : R →ₐ[k] k)
    (hπ : π ≠ 0) (hρ : ρ π = 0)
    (hs : ∀ x : R, ∃ y : R, x = algebraMap k R (ρ x) + π*y) :
    ∃ φ : R →ₐ[k] PowerSeries k, φ π = PowerSeries.X ∧ ∀ x, (φ x).constantCoeff = ρ x := by
  obtain ⟨T,hT,hc,ha,hs',hm⟩ := uniform_tail π ρ hπ hρ hs
  let f (x : R) := PowerSeries.mk fun n => ρ ((T^[n]) x)
  have c0 (x) : coeff 0 (f x) = ρ x := coeff_mk _ _
  have c0' (x) : constantCoeff (f x) = ρ x := by rw [← coeff_zero_eq_constantCoeff_apply,c0]
  have cs (x) (n : ℕ) : coeff (n+1) (f x) = coeff n (f (T x)) := by
    simp only [f,coeff_mk,Function.iterate_succ_apply]
  have form (x) : f x = C (ρ x) + X * f (T x) := by
    ext n
    cases n with
    | zero => rw [c0,map_add,coeff_zero_C,coeff_zero_X_mul,add_zero]
    | succ n => rw [cs,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul]
  have fa (x y) : f (x+y) = f x + f y := by
    ext n
    rw [map_add]
    induction n generalizing x y with
    | zero => rw [c0,c0,c0,map_add]
    | succ n ih => rw [cs,cs,cs,ha,ih]
  have fz : f 0 = 0 := by simpa using (fa 0 0).symm
  have fc (c : k) : f (algebraMap k R c) = C c := by
    rw [form, hc, fz, mul_zero, add_zero, ρ.commutes]
    rfl
  have fo : f 1 = 1 := by simpa using fc 1
  have fs (c : k) (x : R) : f (algebraMap k R c * x) = C c * f x := by
    ext n
    rw [coeff_C_mul]
    induction n generalizing x with
    | zero => rw [c0,c0,map_mul,ρ.commutes]; rfl
    | succ n ih => rw [cs,cs,hs',ih]
  have prod (x y) : f x * f y =
      C (ρ x * ρ y) + X * (f (T x) * f y + C (ρ x) * f (T y)) := by
    calc
      _ = C (ρ x) * f y + X * f (T x) * f y := by rw [← add_mul, ← form]
      _ = C (ρ x) * (C (ρ y) + X * f (T y)) + X * f (T x) * f y := by rw [← form]
      _ = _ := by rw [map_mul]; ring
  have fm (x y) : f (x*y) = f x * f y := by
    ext n
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
        c0',map_mul,map_mul,c0',c0']
    | succ n ih =>
      rw [prod x y,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul,cs,hm,fa,fs,map_add,
        map_add,ih]
  let φ : R →ₐ[k] PowerSeries k :=
    { toFun := f
      map_add' := fa
      map_zero' := fz
      map_mul' := fm
      map_one' := fo
      commutes' := fc }
  refine ⟨φ,?_,c0'⟩
  change f π = X
  rw [form,hρ,hT,fo,map_zero,mul_one,zero_add]

#print axioms uniformExpansion
end Buchi.S4
