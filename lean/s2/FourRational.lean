import FourProjection

namespace Buchi.S2

/-- Rational abscissa supplied by the outside entries. -/
def FourKind.x (r : FourKind) (a b : ℚ) : ℚ := r.k*(a/b)^2

theorem FourKind.x_nonneg (r : FourKind) (a b : ℚ) : 0 ≤ (r.x a b).num := by
  rw [Rat.num_nonneg]
  unfold FourKind.x
  positivity

private theorem common_den (s : Finset ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ s, ∃ m : ℤ, (m:ℚ) = x*d := by
  let d : ℤ := ∏ y ∈ s, (y.den:ℤ)
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun y _ => by exact_mod_cast y.den_ne_zero), ?_⟩
  intro x hx
  obtain ⟨z,hz⟩ : (x.den:ℤ) ∣ d := Finset.dvd_prod_of_mem _ hx
  refine ⟨x.num*z, ?_⟩
  have h : (x.num:ℚ) = x*x.den :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp x.num_div_den
  rw [hz, Int.cast_mul, Int.cast_mul, Int.cast_natCast, h, mul_assoc]

/-- The normalized rational abscissa determines the whole quartet when
    its projective height parameter is below 105. -/
theorem four_rat_endpoint (r : FourKind) (a u v b t : ℚ)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
    (hh : max (r.x a b).num ((r.x a b).den:ℤ) < 105) : t = 0 := by
  by_contra ht0
  obtain ⟨d,hd,hs⟩ := common_den {a,u,v,b}
  obtain ⟨A,hA⟩ := hs a (by simp)
  obtain ⟨U,hU⟩ := hs u (by simp)
  obtain ⟨V,hV⟩ := hs v (by simp)
  obtain ⟨B,hB⟩ := hs b (by simp)
  let T := U^2-A^2
  have ht : (T:ℚ) = t*d^2 := by
    unfold T
    push_cast
    rw [hU,hA,mul_pow,hu]
    ring
  have hnT : T ≠ 0 := by
    intro hz
    exact mul_ne_zero ht0 (pow_ne_zero 2 (by exact_mod_cast hd : (d:ℚ) ≠ 0))
      (ht.symm.trans (by simp [hz]))
  have hu' : U^2 = A^2 + T := by unfold T; ring
  have hv' : V^2 = A^2 + r.j*T := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ht,hA,hV,mul_pow,hv]
    ring
  have hb' : B^2 = A^2 + r.last*T := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ht,hA,hB,mul_pow,hb]
    ring
  have hn : b ≠ 0 := by
    intro hb0
    have hB0 : B = 0 := Int.cast_injective (α := ℚ) (by simp [hB,hb0])
    have hne : A.natAbs ≠ 0 ∨ U.natAbs ≠ 0 ∨ V.natAbs ≠ 0 ∨ B.natAbs ≠ 0 := by
      by_contra! he
      have hAz : A = 0 := by omega
      have hUz : U = 0 := by omega
      exact hnT (by simp [T,hAz,hUz])
    obtain ⟨hc,he⟩ := four_int_projection r A U V B _ hu' hv' hb'
    exact (four_no_pole r _ _ _ _ hc he hne).ne' (by simp [hB0])
  let q := r.x a b
  have hq : (q.num:ℚ) = q*q.den :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ) ≠ 0)).mp q.num_div_den
  have he : q.num * B^2 = (q.den:ℤ) * r.k * A^2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hA, hB, hq]
    unfold q FourKind.x
    field_simp
  exact hnT (four_int_endpoint r A U V B T q.num q.den hu' hv' hb' (r.x_nonneg a b)
    (by exact_mod_cast q.den_pos) he hh)

#print axioms four_rat_endpoint
end Buchi.S2
