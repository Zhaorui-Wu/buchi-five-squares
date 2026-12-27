import FourRelation

namespace Buchi.S2
open FourKind

/-- Three square coordinates on the consecutive cubic impose a different
    test from the original four-root projection: the shifts are 1 and 4. -/
private theorem trace_check :
    ((List.range 11).all fun a => (List.range 11).all fun b =>
      a == 0 || b == 0 || !(sq (a*a+b*b) && sq (a*a+4*(b*b)))) = true := by
  decide +kernel

private theorem trace_screen {x : ℚ} {a b n : ℕ}
    (hx : x.num = (a:ℤ)^2) (hb : x.den = b^2) (hs : IsSquare (x+n)) :
    sq (a*a+n*(b*b)) = true := by
  have hn : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have he := (div_eq_iff hn).mp x.num_div_den
  rw [hx,hb] at he
  push_cast at he
  obtain ⟨q,hq⟩ := hs
  have ht : IsSquare ((a*a+n*(b*b):ℕ):ℚ) := by
    refine ⟨q*b, ?_⟩
    push_cast
    rw [← pow_two,he,← pow_two,← add_mul,hq]
    ring
  obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp ht
  rw [hz]
  simp [sq,Nat.sqrt_eq,pow_two]

theorem trace_abscissa_zero (P : consecutive.curve.Point) (x : ℚ)
    (hp : P.xRep = ![x,1]) (d n : ℤ) (hd : 0 < d)
    (he : d • P = n • consecutive.signPoint)
    (hx : IsSquare x) (h₁ : IsSquare (x+1)) (h₄ : IsSquare (x+4)) : x = 0 := by
  obtain ⟨⟨z,hz⟩,⟨b,hb⟩⟩ := Rat.isSquare_iff.mp hx
  let a := z.natAbs
  have ha : x.num = (a:ℤ)^2 := by simp [a,hz,pow_two]
  rw [← pow_two] at hb
  have hn : 0 ≤ x.num := ha.symm ▸ sq_nonneg _
  have h := (ofX hp hn).sign_bound d n hd (by simp) he
  have hmax := fourHeight_lt x.num x.den consecutive.c consecutive.e hn
    (Int.natCast_nonneg _) x.isCoprime_num_den consecutive.parameters h
  rw [ha,hb] at hmax
  have ha' : a < 11 := by
    have ht : (a:ℤ)^2 < 105 := (max_lt_iff.mp hmax).1
    by_contra! h
    nlinarith [show (11:ℤ) ≤ a by exact_mod_cast h]
  have hb' : b < 11 := by
    have ht : b^2 < 105 := by exact_mod_cast (max_lt_iff.mp hmax).2
    by_contra! h
    nlinarith
  have h₁' := trace_screen (n := 1) ha hb (by simpa)
  have h₄' := trace_screen (n := 4) ha hb (by simpa)
  have hb0 : b ≠ 0 := by intro hz; exact x.den_ne_zero (by simp [hb,hz])
  have ht := List.all_eq_true.mp (List.all_eq_true.mp trace_check a
    (List.mem_range.mpr ha')) b (List.mem_range.mpr hb')
  have ha0 : a = 0 := by simpa [hb0,show sq (a*a+b*b) = true by simpa using h₁',h₄'] using ht
  rw [← x.num_div_den,ha,ha0]
  simp

#print axioms trace_abscissa_zero
end Buchi.S2
