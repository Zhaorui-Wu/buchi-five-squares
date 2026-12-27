import FourWindows

namespace Buchi.S2
open FourKind

variable {L : Type} [Field L] [CharZero L] [DecidableEq L]

theorem pair_restriction_gap (τ : L →+* L) (r : FourKind) (a u v b t : L)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
    (ht : t ≠ 0) (hn : b ≠ 0) (A U V : ℚ)
    (ha' : a = A*b) (hu' : u = U*b) (hv' : v = V*b)
    (hr : PairRestriction τ r (r.k*(a/b)^2) (r.ell*a*u*v/b^3)) : False := by
  let s := U^2-A^2
  rw [ha',hu',mul_pow,mul_pow] at hu
  rw [ha',hv',mul_pow,mul_pow] at hv
  rw [ha',mul_pow] at hb
  have he : t = (s:L)*b^2 := by
    unfold s
    push_cast
    linear_combination -hu
  have hs : s ≠ 0 := by
    intro hz
    exact ht (by rw [he,hz,Rat.cast_zero,zero_mul])
  have eu : U^2 = A^2+s := by unfold s; ring
  have ev : V^2 = A^2+r.j*s := by
    apply Rat.cast_injective (α := L)
    rw [Rat.cast_add,Rat.cast_pow,Rat.cast_pow,Rat.cast_mul,Rat.cast_natCast]
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [he] at hv
    linear_combination hv
  have eb : (1:ℚ)^2 = A^2+r.last*s := by
    apply Rat.cast_injective (α := L)
    rw [Rat.cast_add,Rat.cast_pow,Rat.cast_pow,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one]
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [he] at hb
    linear_combination hb
  have hx : r.k*(a/b)^2 = ((r.x A 1 : ℚ):L) := by
    simp [x,ha',hn]
  have hy : r.ell*a*u*v/b^3 = ((r.ell*A*U*V/(1:ℚ)^3 : ℚ):L) := by
    rw [ha',hu',hv']
    push_cast
    field_simp
  rw [hx,hy] at hr
  have hc := (r.curve_eq (r.x A 1) (r.ell*A*U*V/1^3)).mpr
    (r.cubic A U V 1 s eu ev eb one_ne_zero)
  obtain ⟨d,n,hd,hnd,hP⟩ := hr.rational hc
  exact hs (four_project_relation r A U V 1 s eu ev eb one_ne_zero d n hd hnd hP)

/-- A nonconstant progression cannot be a single conjugate orbit under
    the four-coordinate contact and restriction hypotheses. -/
theorem four_restriction_exclude (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (A B : L) (hB : B ≠ 0) (y : Fin 5 → L) (hy : ∀ i, y i ^ 2 = A + i.val*B)
    (hr : WindowRestrictions τ y) : False := by
  obtain ⟨h₃,h₅⟩ := four_trace_alternatives τ hτ fix A B hB y hy
    (hr.consecutive_trace 0 1 2 3 (by decide)) (hr.consecutive_trace 1 2 3 4 (by decide))
  obtain ⟨_,_,hn,p,hq,_⟩ := four_trace_gap τ fix A B hB y hy h₃ h₅
  obtain ⟨a,u,v,b,hw,ha,hu,hv,hb⟩ := window_omit p
  obtain ⟨t,ht,eu,ev,eb⟩ := hw.squares A B hB y hy
  obtain ⟨A',ha'⟩ := hq a b ha hb
  obtain ⟨U,hu'⟩ := hq u b hu hb
  obtain ⟨V,hv'⟩ := hq v b hv hb
  exact pair_restriction_gap τ (omitRow p) _ _ _ _ _ eu ev eb ht (hn b) A' U V
    ha' hu' hv' (hr _ a u v b hw (hn b))

#print axioms four_restriction_exclude
end Buchi.S2
