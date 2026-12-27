import FourQuartet
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

open WeierstrassCurve
namespace Buchi.S2.FourKind
noncomputable section

/-- The three rational curves of the four-coordinate boundary test. -/
def curve (r : FourKind) : Affine ℚ :=
  ⟨0, (r.c:ℚ)+r.e, 0, (r.c:ℚ)*r.e, 0⟩

instance curve_elliptic (r : FourKind) : r.curve.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  cases r <;> norm_num [curve, c, e, Δ, b₂, b₄, b₆, b₈]

theorem curve_eq (r : FourKind) (x y : ℚ) :
    r.curve.Equation x y ↔ y^2 = x*(x+r.c)*(x+r.e) := by
  rw [Affine.equation_iff]
  simp [curve]
  ring_nf

def signPoint (r : FourKind) : r.curve.Point :=
  .mk ((r.curve_eq r.k r.ell).mpr (by cases r <;> norm_num [k, ell, c, e]))

def project (r : FourKind) (a u v b t : ℚ)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
    (hn : b ≠ 0) : r.curve.Point :=
  .mk ((r.curve_eq (r.x a b) (r.ell*a*u*v/b^3)).mpr (r.cubic a u v b t hu hv hb hn))

variable {r : FourKind}

/-- Nonnegative primitive projective coordinates, allowing infinity. -/
structure Coord (P : r.curve.Point) (X : ℤ × ℤ) : Prop where
  left : 0 ≤ X.1
  right : 0 ≤ X.2
  cop : IsCoprime X.1 X.2
  rep : ∃ m : ℚ, m ≠ 0 ∧ (X.1:ℚ) = m * P.xRep 0 ∧ (X.2:ℚ) = m * P.xRep 1

theorem signCoord (r : FourKind) : Coord r.signPoint (r.k,1) :=
  ⟨Int.natCast_nonneg _, zero_le_one, isCoprime_one_right,
    1, one_ne_zero, by simp [signPoint, Affine.Point.mk], by simp [signPoint, Affine.Point.mk]⟩

theorem ofX {P : r.curve.Point} {x : ℚ} (hp : P.xRep = ![x,1]) (h : 0 ≤ x.num) :
    Coord P (x.num,x.den) := by
  have hn : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  refine ⟨h,Int.natCast_nonneg _,x.isCoprime_num_den,x.den,hn,?_,?_⟩
  · simp [hp,mul_comm]
  · simp [hp]

theorem Coord.naive_eq {P : r.curve.Point} {A B : ℤ} (h : Coord P (A,B)) :
    P.naiveHeight = fourLog (A,B) := by
  obtain ⟨m,hm,h₁,h₂⟩ := h.rep
  have he : m • P.xRep = (Int.cast : ℤ → ℚ) ∘ ![A,B] := by
    ext i
    fin_cases i <;> simp [← h₁, ← h₂]
  have hA : 0 ≤ A := h.left
  have hB : 0 ≤ B := h.right
  have hg : Finset.univ.gcd ![A,B] = 1 := by
    simpa [Finset.univ_fin2, Int.normalize_of_nonneg hB, ← Int.coe_gcd A B] using
      Int.isCoprime_iff_gcd_eq_one.mp h.cop
  rw [Affine.Point.naiveHeight_eq_logHeight, ← Height.logHeight_smul_eq_logHeight _ hm,
    he, Rat.logHeight_eq_max_abs_of_gcd_eq_one hg]
  have hm : (⨆ i, |![A,B] i|) = max A B := by
    refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp [abs_of_nonneg hA, abs_of_nonneg hB]
    · exact Finite.le_ciSup_of_le 0 (by simp [abs_of_nonneg hA])
    · exact Finite.le_ciSup_of_le 1 (by simp [abs_of_nonneg hB])
  rw [hm]
  rfl

#print axioms Coord.naive_eq
end
end Buchi.S2.FourKind
