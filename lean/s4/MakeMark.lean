import MakeMarkPole

open AlgebraicFunctionFields.V Module
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]

open Polynomial in
omit [CharZero k] in
theorem splitThird (x : F) (A B C D : k) (hA : A ≠ 0) :
    ∃ r s t : k, algebraMap k F A * x^3 + algebraMap k F B * x^2 + algebraMap k F C * x +
    algebraMap k F D =
    algebraMap k F A * (x - algebraMap k F r) * (x - algebraMap k F s) * (x - algebraMap k F t) := by
  let P := Cubic.mk A B C D
  have hP : P.a ≠ 0 := hA
  obtain ⟨r,s,t,hr⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id k) hP).mp
    (IsAlgClosed.splits _)
  refine ⟨r,s,t,?_⟩
  have he := congrArg (aeval x) (Cubic.eq_prod_three_roots hP hr)
  simpa [P, Cubic.toPoly, Cubic.map] using he

/-- Complete the square, factor the cubic over k, and rescale the ordinate. -/
theorem splitEquation {x y : F} {a b c d e f : k} (ha : a ≠ 0)
    (hy : y^2 = algebraMap k F a * x^3 + algebraMap k F b * x * y +
            algebraMap k F c * x^2 + algebraMap k F d * y + algebraMap k F e * x +
            algebraMap k F f) :
    ∃ (z : F) (r s t : k), z^2 =
      (x - algebraMap k F r) * (x - algebraMap k F s) * (x - algebraMap k F t) := by
  have ha' : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  obtain ⟨r,s,t,hs⟩ := splitThird x (4*a) (4*c+b^2) (4*e+2*b*d) (4*f+d^2) ha'
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (4*a) zero_lt_two
  refine ⟨(2*y - (algebraMap k F b * x + algebraMap k F d)) / algebraMap k F u, r,s,t,?_⟩
  rw [div_pow, ← map_pow, hu, div_eq_iff ((map_ne_zero _).mpr ha'), mul_comm _ (algebraMap k F (4*a)),
    ← mul_assoc, ← mul_assoc, ← hs]
  simp only [map_add,map_mul,map_pow,map_ofNat]
  linear_combination 4 * hy

variable [submoduleInProof_4 k F]

omit [CharZero k] in
theorem noRepeated (hg : genusImpl k F = 1)
    {q : valuationSubringInProof k F} {x : F} (hx : PurePole q 2 x) {z : F} (a b : k)
    (he : z^2 = (x - algebraMap k F a)^2 * (x - algebraMap k F b)) : False := by
  have hq := valuationIdentityIdentity_10 hx.eq
  have hn : x - algebraMap k F a ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, q.algebraMapEqZero] at hq
    omega
  refine solePoleNonsquare q hg ((shiftPole q (by omega : q.valuationIdentity x < 0) b).trans hq)
    (fun P h => regularShift P ((P.vAddIffValuation x).mpr ?_) b) (z / (x - algebraMap k F a)) ?_
  · simpa [h] using withZeroIff.mp hx.mem P
  · rw [div_pow, he, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]

/-- Geometric split Weierstrass data at any chosen place of a genus-one field. -/
theorem existsMark (hg : genusImpl k F = 1) (q : valuationSubringInProof k F) :
    ∃ M : Mark k F, M.q = q := by
  obtain ⟨x,hx⟩ := existsPurePole hg q 2 (by decide)
  obtain ⟨y,hy⟩ := existsPurePole hg q 3 (by decide)
  obtain ⟨a,b,c,d,e,f,ha,h⟩ := poleCubic hg hx hy
  obtain ⟨z,r,s,t,hz⟩ := splitEquation ha h
  have hrs : s ≠ r := by
    rintro rfl
    exact noRepeated hg hx (z := z) s t (by rw [hz]; ring)
  have hrt : t ≠ r := by
    rintro rfl
    exact noRepeated hg hx (z := z) t s (by rw [hz]; ring)
  have hst : s ≠ t := by
    rintro rfl
    exact noRepeated hg hx (z := z) s r (by rw [hz]; ring)
  have hq := valuationIdentityIdentity_10 hx.eq
  refine ⟨⟨q,x - algebraMap k F r,z,s-r,t-r,sub_ne_zero.mpr hrs,sub_ne_zero.mpr hrt,
    fun e => hst (sub_left_inj.mp e), ?_,
    (shiftPole q (by omega : q.valuationIdentity x < 0) r).trans hq, ?_⟩,rfl⟩
  · rw [hz, map_sub, map_sub]
    ring
  · intro P hP
    apply regularShift
    apply (P.vAddIffValuation _).mpr
    simpa [hP] using withZeroIff.mp hx.mem P

#print axioms existsMark
end Buchi.S4
