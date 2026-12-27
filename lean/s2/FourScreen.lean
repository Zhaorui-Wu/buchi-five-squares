import Mathlib
import Endpoints

namespace Buchi.S2

/-- The three possible four-index projections, up to reversal. -/
inductive FourKind
  | consecutive
  | symmetric
  | asymmetric

namespace FourKind

def k : FourKind → ℕ
  | consecutive => 2
  | symmetric => 3
  | asymmetric => 6

def c : FourKind → ℕ
  | consecutive => 1
  | symmetric => 1
  | asymmetric => 2

def e : FourKind → ℕ
  | consecutive => 4
  | symmetric => 9
  | asymmetric => 6

theorem k_dvd (r : FourKind) : r.k ∣ 6 := by cases r <;> decide
theorem k_pos (r : FourKind) : 0 < r.k := by cases r <;> decide

end FourKind

/-- A rational square which is a natural number is an integral square. -/
private theorem sq_cancel {n g t : ℕ} (hg : 0 < g) (h : n*g^2 = t^2) : sq n = true := by
  have hs : IsSquare (n : ℚ) := by
    refine ⟨(t:ℚ)/g, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero _ (by positivity : (g:ℚ) ≠ 0))]
    exact_mod_cast h
  obtain ⟨s, hs⟩ := Rat.isSquare_natCast_iff.mp hs
  exact beq_iff_eq.mpr ((Nat.exists_mul_self' n).mp ⟨s, by rw [pow_two, ← hs]⟩)

private theorem screen_row {k c a b u g : ℕ} (hg : 0 < g)
    (h : (k+c)*u^2 = k*(a*g)^2 + c*(b*g)^2) :
    sq ((k+c)*(k*(a*a)+c*(b*b))) = true := by
  apply sq_cancel (t := (k+c)*u) hg
  calc
    _ = (k+c)*(k*(a*g)^2+c*(b*g)^2) := by ring
    _ = _ := by rw [← h]; ring

/-- Obtain both integral square screens after reducing just the ratio of
    the two outside coordinates. There is no integrality assumption on
    the two middle coordinates after that reduction. -/
theorem four_screens (r : FourKind) (a b u v g : ℕ) (hg : 0 < g)
    (hu : (r.k+r.c)*u^2 = r.k*(a*g)^2 + r.c*(b*g)^2)
    (hv : (r.k+r.e)*v^2 = r.k*(a*g)^2 + r.e*(b*g)^2) :
    screens a b = true := by
  have hu' := screen_row hg hu
  have hv' := screen_row hg hv
  cases r <;> norm_num [FourKind.k, FourKind.c, FourKind.e, screens] at hu' hv' ⊢ <;> tauto

/-- Any small projective representative of the abscissa suffices; its
    coordinates need not already be coprime. -/
theorem four_reduced_bounds (r : FourKind) (a b A B : ℕ)
    (hab : a.Coprime b) (hB : 0 < B)
    (he : A*b^2 = B*r.k*a^2) (hh : max A B < 105) :
    a*a < 105 ∧ b*b < 105 * Nat.gcd 6 (b*b) := by
  have hc : (a^2).Coprime (b^2) := (hab.pow_left _).pow_right _
  obtain ⟨hA,hB'⟩ := max_lt_iff.mp hh
  rw [← pow_two, ← pow_two]
  constructor
  · by_cases ha : a = 0
    · simp [ha]
    have hpos := Nat.mul_pos (Nat.mul_pos hB r.k_pos) (pow_pos (Nat.pos_of_ne_zero ha) 2)
    rw [← he] at hpos
    have hd : a^2 ∣ A := hc.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left _ _)
    exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos) hd).trans_lt hA
  · have hd : b^2 ∣ B*r.k := hc.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left _ _)
    have hd' : b^2 ∣ B * Nat.gcd 6 (b^2) := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (hd.trans (Nat.mul_dvd_mul_left B r.k_dvd)) (dvd_mul_left _ _)
    have hg := Nat.gcd_pos_of_pos_left (b^2) (by decide : 0 < 6)
    exact (Nat.le_of_dvd (Nat.mul_pos hB hg) hd').trans_lt (Nat.mul_lt_mul_of_pos_right hB' hg)

/-- The last coordinate cannot be a pole on any rational quartet. -/
theorem four_no_pole (r : FourKind) (a u v b : ℕ)
    (hu : (r.k+r.c)*u^2 = r.k*a^2 + r.c*b^2)
    (hv : (r.k+r.e)*v^2 = r.k*a^2 + r.e*b^2)
    (hn : a ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0 ∨ b ≠ 0) : 0 < b := by
  by_contra! hb
  have hz := Nat.eq_zero_of_le_zero hb
  subst b
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hu hv
  by_cases ha : a = 0
  · subst a
    have h1 : u = 0 := by
      have hp : 0 < r.k+r.c := Nat.add_pos_left r.k_pos _
      by_contra h
      exact (Nat.mul_pos hp (pow_pos (Nat.pos_of_ne_zero h) 2)).ne' (by simpa using hu)
    have h2 : v = 0 := by
      have hp : 0 < r.k+r.e := Nat.add_pos_left r.k_pos _
      by_contra h
      exact (Nat.mul_pos hp (pow_pos (Nat.pos_of_ne_zero h) 2)).ne' (by simpa using hv)
    simp [h1,h2] at hn
  have hsq : sq ((r.k+r.c)*r.k) = true := by
    apply sq_cancel (t := (r.k+r.c)*u) (Nat.pos_of_ne_zero ha)
    rw [mul_assoc, ← hu]
    ring
  exact (show sq ((r.k+r.c)*r.k) ≠ true by cases r <;> decide +kernel) hsq

/-- A rational quartet with small abscissa has matching outer squares. -/
theorem four_endpoint (r : FourKind) (a u v b A B : ℕ)
    (hu : (r.k+r.c)*u^2 = r.k*a^2 + r.c*b^2)
    (hv : (r.k+r.e)*v^2 = r.k*a^2 + r.e*b^2)
    (hn : a ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0 ∨ b ≠ 0)
    (hB : 0 < B) (he : A*b^2 = B*r.k*a^2) (hh : max A B < 105) : a = b := by
  have hb := four_no_pole r a u v b hu hv hn
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have h1 : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : b / g * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hcop : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  have he' : A*(b/g)^2 = B*r.k*(a/g)^2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hg 2)
    rw [mul_assoc, mul_assoc (B*r.k), ← mul_pow, ← mul_pow, h1, h2]
    exact he
  obtain ⟨hl,hr⟩ := four_reduced_bounds r _ _ A B hcop hB he' hh
  have hscreen := four_screens r (a/g) (b/g) u v g hg (by rwa [h1,h2]) (by rwa [h1,h2])
  have h := endpoints _ _ (Nat.pos_of_mul_pos_right (h2.symm ▸ hb)) hl hr hscreen
  exact h1.symm.trans ((congrArg (· * g) h).trans h2)

#print axioms four_endpoint
end Buchi.S2
