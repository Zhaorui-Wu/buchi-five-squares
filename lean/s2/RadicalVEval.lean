import RadicalVBasic

namespace Buchi.S2.Radical
noncomputable section
open MvPolynomial
variable {R : Type*} [CommRing R]

theorem V_eval (t : ℕ) (x y u v w : R)
    (h2 : u^2 = (1-2)*x^2 + 2*y^2 + 2*(2-1))
    (h3 : v^2 = (1-3)*x^2 + 3*y^2 + 3*(3-1))
    (h4 : w^2 = (1-4)*x^2 + 4*y^2 + 4*(4-1)) :
    aeval ![x, y, x+(t:R)*y+(t:R)^2*u+(t:R)^3*v+(t:R)^4*w] (V t) = 0 := by
  let e : R3 →ₐ[ℤ] R := aeval ![x, y, x+(t:R)*y+(t:R)^2*u+(t:R)^3*v+(t:R)^4*w]
  have eb : e (base t) = ((t:R)^2*u+(t:R)^3*v+(t:R)^4*w)^2 := by
    simp [e, base]
    ring
  have e2 : e (q t 2) = ((t:R)^2*u)^2 := by
    rw [mul_pow, h2]
    norm_num [e, q, f]
  have e3 : e (q t 3) = ((t:R)^3*v)^2 := by
    rw [mul_pow, h3]
    norm_num [e, q, f]
  have e4 : e (q t 4) = ((t:R)^4*w)^2 := by
    rw [mul_pow, h4]
    norm_num [e, q, f]
  have hev : e (V t) = eliminate (e (base t)) (e (q t 2)) (e (q t 3)) (e (q t 4)) :=
    eliminate_map e.toRingHom _ _ _ _
  change e (V t) = 0
  rw [hev, eb, e2, e3, e4, sign_product, show (t:R)^2*u+(t:R)^3*v+(t:R)^4*w -
    (t:R)^2*u - ((t:R)^3*v+(t:R)^4*w) = 0 by ring]
  simp

theorem V_projection {K : Type} [CommRing K] (t : ℕ) (Y : Fin 5 → K)
    (h : ∀ i : Fin 5, 2 ≤ i.val →
      (Y i)^2 = (1-(i.val:K))*(Y 0)^2 + (i.val:K)*(Y 1)^2 + (i.val:K)*(i.val-1:K)) :
    aeval ![Y 0, Y 1, ProjectChoice.Z t Y] (V t) = 0 := by
  have eq : ProjectChoice.Z t Y = Y 0 + (t:K)*Y 1 + (t:K)^2*Y 2 + (t:K)^3*Y 3 + (t:K)^4*Y 4 := by
    simp [ProjectChoice.Z, Fin.sum_univ_succ]
    ring
  rw [eq]
  exact V_eval t _ _ _ _ _ (by simpa using h 2 le_rfl) (by simpa using h 3 (by decide))
    (by simpa using h 4 (by decide))

#print axioms V_projection
end
end Buchi.S2.Radical
