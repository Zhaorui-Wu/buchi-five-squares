import FourScreen

namespace Buchi.S2
namespace FourKind

/-- The selected indices are 0, 1, j, last. -/
def j : FourKind → ℕ
  | consecutive => 2
  | symmetric => 3
  | asymmetric => 2

def last : FourKind → ℕ
  | consecutive => 3
  | symmetric => 4
  | asymmetric => 4

def ell : FourKind → ℕ
  | consecutive => 6
  | symmetric => 12
  | asymmetric => 24

theorem parameters (r : FourKind) :
    ((r.c:ℤ) = 1 ∧ (r.e:ℤ) = 4) ∨ ((r.c:ℤ) = 1 ∧ (r.e:ℤ) = 9) ∨
    ((r.c:ℤ) = 2 ∧ (r.e:ℤ) = 6) := by cases r <;> decide

/-- The two shifted abscissa identities hold before division by b. -/
theorem projection {F : Type} [CommRing F] (r : FourKind) (a u v b t : F)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t) :
    ((r.k:F)+r.c)*u^2 = r.k*a^2 + r.c*b^2 ∧
    ((r.k:F)+r.e)*v^2 = r.k*a^2 + r.e*b^2 := by
  rw [hu,hv,hb]
  cases r <;> norm_num [k,c,e,j,last] <;> constructor <;> ring

/-- The abscissa and ordinate obtained from the four roots satisfy the
    Weierstrass equation over any field, not just for sign points. -/
theorem cubic {F : Type} [Field F] (r : FourKind) (a u v b t : F)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
    (hn : b ≠ 0) :
    let x := (r.k:F)*(a/b)^2
    let y := (r.ell:F)*a*u*v/b^3
    y^2 = x*(x+r.c)*(x+r.e) := by
  intro x y
  obtain ⟨hc,he⟩ := r.projection a u v b t hu hv hb
  have h : (r.ell:F)^2 = (r.k:F)*(r.k+(r.c:F))*(r.k+(r.e:F)) := by
    cases r <;> norm_num [ell,k,c,e]
  unfold x y
  field_simp
  rw [mul_comm (a^2) (r.k:F), mul_comm (b^2) (r.c:F), mul_comm (b^2) (r.e:F),
    ← hc, ← he, h]
  ring

end FourKind

theorem four_int_projection (r : FourKind) (a u v b t : ℤ)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t) :
    (r.k+r.c)*u.natAbs^2 = r.k*a.natAbs^2 + r.c*b.natAbs^2 ∧
    (r.k+r.e)*v.natAbs^2 = r.k*a.natAbs^2 + r.e*b.natAbs^2 := by
  obtain ⟨hc,he⟩ := r.projection a u v b t hu hv hb
  constructor <;> apply Nat.cast_injective (R := ℤ) <;>
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Int.natCast_natAbs,sq_abs]
  · exact hc
  · exact he

/-- Small height at any one of the three projected abscissas rules out a
    nonconstant progression. The input consists of ordinary signed integers. -/
theorem four_int_endpoint (r : FourKind) (a u v b t A B : ℤ)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
    (hA : 0 ≤ A) (hB : 0 < B) (he : A*b^2 = B*r.k*a^2) (hh : max A B < 105) :
    t = 0 := by
  obtain ⟨hu',hv'⟩ := four_int_projection r a u v b t hu hv hb
  have he' : A.natAbs*b.natAbs^2 = B.natAbs*r.k*a.natAbs^2 := by
    apply Nat.cast_injective (R := ℤ)
    simpa only [Nat.cast_mul,Nat.cast_pow,Int.natCast_natAbs,sq_abs,
      abs_of_nonneg hA,abs_of_pos hB] using he
  have hh' : max A.natAbs B.natAbs < 105 := by omega
  have hsq : a.natAbs = b.natAbs := by
    by_cases hn : a.natAbs ≠ 0 ∨ u.natAbs ≠ 0 ∨ v.natAbs ≠ 0 ∨ b.natAbs ≠ 0
    · exact four_endpoint r _ _ _ _ _ _ hu' hv' hn (by omega) he' hh'
    · omega
  have h := Int.natAbs_eq_iff_sq_eq.mp hsq
  cases r <;> norm_num [FourKind.last] at hb <;> linarith

#print axioms FourKind.cubic
#print axioms four_int_endpoint
end Buchi.S2
