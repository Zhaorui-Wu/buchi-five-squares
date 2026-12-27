import FourSingleton
import FourRestriction

namespace Buchi.S2
open FourKind FourContacts WeierstrassCurve
noncomputable section

def signQ (s : Bool) : ℚ := if s then -1 else 1

theorem signQ_sq (s : Bool) : signQ s ^ 2 = 1 := by cases s <;> norm_num [signQ]

def asymmetricProjection (a u v b : ℚ) (ha : a^2 = 1) (hu : u^2 = 1)
    (hv : v^2 = 1) (hb : b^2 = 1) : asymmetric.curve.Point :=
  asymmetric.project a u v b 0 (by rw [ha,hu,add_zero])
    (by rw [ha,hv,mul_zero,add_zero]) (by rw [ha,hb,mul_zero,add_zero])
    (fun hz => by rw [hz] at hb; norm_num at hb)

theorem asymmetric_sign_point (a u v b : Bool) :
    asymmetricProjection (signQ a) (signQ u) (signQ v) (signQ b)
      (signQ_sq a) (signQ_sq u) (signQ_sq v) (signQ_sq b) =
      parity asymmetric.signPoint a u v b := by
  cases a <;> cases u <;> cases v <;> cases b <;>
    norm_num [asymmetricProjection,project,parity,signQ,signPoint,Affine.Point.mk,
      Affine.Point.neg_some,Affine.negY,curve,k,ell,x]

variable {L : Type} [Field L]

/-- When the square progression is constant, one common projective
    rescaling makes all entries rational and equal to ±1. -/
theorem constant_signs (y : Fin 5 → L) (hn : ∃ i, y i ≠ 0)
    (hc : ∀ i j, y i ^ 2 = y j ^ 2) :
    ∃ z : L, z ≠ 0 ∧ ∃ s : Fin 5 → Bool, ∀ i, y i = signQ (s i)*z := by
  obtain ⟨j,hj⟩ := hn
  have h (i : Fin 5) : ∃ s : Bool, y i = signQ s * y j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc i j) with h|h
    · exact ⟨false, by simpa [signQ] using h⟩
    · exact ⟨true, by simpa [signQ] using h⟩
  choose s hs using h
  exact ⟨y j,hj,s,hs⟩

/-- For a sign orbit, only the two asymmetric restrictions and the
    contact sum for one pair of indices are needed. The boundary point
    in each restriction is given by the actual cubic projection. -/
def SingletonRestrictions (y : Fin 5 → L) : Prop :=
  ∀ (z : L), z ≠ 0 → ∀ q : Fin 5 → ℚ, (∀ i, y i = q i*z) →
    ∀ hq : ∀ i, q i ^ 2 = 1, ∃ (h : FiveContacts) (m : ℤ), 0 < m ∧
      (∀ a b c d e, 0 ≤ h a b c d e) ∧ h.Pair13 m ∧
      PairSums h.omit₁ m ∧ PairSums h.omit₃ m ∧
      Restriction h.omit₁ m (m • asymmetricProjection (q 4) (q 3) (q 2) (q 0)
        (hq 4) (hq 3) (hq 2) (hq 0)) asymmetric.signPoint ∧
      Restriction h.omit₃ m (m • asymmetricProjection (q 0) (q 1) (q 2) (q 4)
        (hq 0) (hq 1) (hq 2) (hq 4)) asymmetric.signPoint

theorem four_constant_exclude (y : Fin 5 → L) (hn : ∃ i, y i ≠ 0)
    (hc : ∀ i j, y i ^ 2 = y j ^ 2) (hs : SingletonRestrictions y) : False := by
  obtain ⟨z,hz,s,hy⟩ := constant_signs y hn hc
  obtain ⟨h,m,hm,hn,hp,hp₁,hp₃,hr₁,hr₃⟩ := hs z hz (fun i => signQ (s i)) hy
    (fun i => signQ_sq (s i))
  rw [asymmetric_sign_point] at hr₁ hr₃
  exact FiveContacts.singleton_exclude (s 0) (s 1) (s 2) (s 3) (s 4)
    h m hm hn hp hp₁ hp₃ hr₁ hr₃

variable [CharZero L] [DecidableEq L]

/-- Single-orbit exclusion for arbitrary common difference, assuming the
    corresponding geometric contact sums and plane restrictions. -/
theorem four_coordinates_exclude (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (A B : L) (y : Fin 5 → L) (hn : ∃ i, y i ≠ 0)
    (hy : ∀ i, y i ^ 2 = A + i.val*B)
    (hs : B = 0 → SingletonRestrictions y)
    (hr : B ≠ 0 → WindowRestrictions τ y) : False := by
  by_cases hb : B = 0
  · exact four_constant_exclude y hn (by intro i j; simp [hy,hb]) (hs hb)
  · exact four_restriction_exclude τ hτ fix A B hb y hy (hr hb)

#print axioms four_coordinates_exclude
end
end Buchi.S2
