import RadicalVBasic

namespace Buchi.S2.Radical
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem eliminate_monic (a b c d : Polynomial R) (ha : a.Monic) (hdeg : a.natDegree = 2)
    (hb : b.natDegree = 0) (hc : c.natDegree = 0) (hd : d.natDegree = 0) :
    (eliminate a b c d).Monic ∧ (eliminate a b c d).natDegree = 8 := by
  have h₁ : b.natDegree < a.natDegree := by omega
  have g : (a+b).Monic := ha.add_of_left (degree_lt_degree h₁)
  have h₂ : (c+d).natDegree < (a+b).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt h₁]
    exact lt_of_le_of_lt (natDegree_add_le c d) (by simp [hc,hd,hdeg])
  have k : (a+b-(c+d)).Monic := g.sub_of_left (degree_lt_degree h₂)
  have hek : ((a+b-(c+d))^2).natDegree = 4 := by
    rw [k.natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt h₂,
      natDegree_add_eq_left_of_natDegree_lt h₁, hdeg]
  have hab : (a*b).natDegree ≤ 2 := natDegree_mul_le.trans (by simp [hdeg,hb])
  have hcd : (c*d).natDegree ≤ 0 := natDegree_mul_le.trans (by simp [hc,hd])
  have h₃ : (4*(a*b+c*d)).natDegree < ((a+b-(c+d))^2).natDegree := by
    rw [hek]
    have h4 : (4:Polynomial R).natDegree = 0 := by norm_num
    exact lt_of_le_of_lt natDegree_mul_le (by
      have := natDegree_add_le (p := a*b) (q := c*d)
      omega)
  have m := (k.pow 2).sub_of_left (degree_lt_degree h₃)
  have hem : (((a+b-(c+d))^2 - 4*(a*b+c*d))^2).natDegree = 8 := by
    rw [m.natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt h₃, hek]
  have h₄ : (64*(a*b)*(c*d)).natDegree < (((a+b-(c+d))^2 - 4*(a*b+c*d))^2).natDegree := by
    rw [hem]
    have h64 : (64:Polynomial R).natDegree = 0 := by norm_num
    exact lt_of_le_of_lt natDegree_mul_le (by
      have := natDegree_mul_le (p := (64:Polynomial R)) (q := a*b)
      omega)
  exact ⟨(m.pow 2).sub_of_left (degree_lt_degree h₄),
    (natDegree_sub_eq_left_of_natDegree_lt h₄).trans hem⟩

theorem V_monic (t : ℕ) (x y : R) :
    (MvPolynomial.aeval ![C x, C y, X] (V t)).Monic ∧
    (MvPolynomial.aeval ![C x, C y, X] (V t)).natDegree = 8 := by
  let e : R3 →ₐ[ℤ] Polynomial R := MvPolynomial.aeval ![C x, C y, X]
  have hq (i : ℕ) : (e (q t i)).natDegree = 0 := by
    have he : e (q t i) = C ((((t:R)^i)^2) * ((1-(i:R))*x^2 + (i:R)*y^2 + (i:R)*(i-1:R))) := by
      simp [e, q, f, map_natCast]
    rw [he, natDegree_C]
  have he : e (base t) = (X - C (x+(t:R)*y))^2 := by
    simp [e, base, map_natCast, ← sub_sub]
  have h : (X - C (x+(t:R)*y)).Monic := monic_X_sub_C _
  have hev : e (V t) = eliminate (e (base t)) (e (q t 2)) (e (q t 3)) (e (q t 4)) :=
    eliminate_map e.toRingHom _ _ _ _
  change (e (V t)).Monic ∧ (e (V t)).natDegree = 8
  rw [hev, he]
  exact eliminate_monic _ _ _ _ (h.pow 2) (by rw [h.natDegree_pow, natDegree_X_sub_C])
    (hq 2) (hq 3) (hq 4)

theorem V_ne (t : ℕ) (x y : R) :
    MvPolynomial.aeval ![C x, C y, X] (V t) ≠ 0 :=
  (V_monic t x y).1.ne_zero

#print axioms V_ne
end
end Buchi.S2.Radical
