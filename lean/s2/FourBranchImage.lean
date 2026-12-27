import FourBranchTrace

open PowerSeries WeierstrassCurve
namespace Buchi.S2.FourBranch
open FourContacts FourKind
noncomputable section
variable {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  (P : ι → FourBranch K)

def mult (i : ι) : ℤ := ((P i).w.order.toNat : ℤ)
def residue (i : ι) (a : Fin 5) : K := ((P i).y a).constantCoeff

def Lift (e : L →+* K) (y : Fin 5 → L) (i : ι) : Prop :=
  ∃ z : K, z ≠ 0 ∧ ∀ a, residue P i a = z*e (y a)

def Orbit (e : L →+* K) (τ : L →+* L) (y : Fin 5 → L) : Prop :=
  ∀ i, mult P i ≠ 0 → Lift P e y i ∨ Lift P e (τ ∘ y) i

def Projected (e : L →+* K) (r : FourKind) (a u v b : Fin 5) (i : ι)
    (p : (r.curveOver L).Point) : Prop :=
  ∃ x y : L, ∃ h : (r.curveOver L).Nonsingular x y, p = .some x y h ∧
    e x = r.k * (residue P i a/residue P i b)^2 ∧
    e y = r.ell * residue P i a * residue P i u * residue P i v / (residue P i b)^3

theorem Lift.denom {P : ι → FourBranch K} {e : L →+* K} {y : Fin 5 → L} {i : ι}
    (h : Lift P e y i) {b : Fin 5} (hb : y b ≠ 0) : residue P i b ≠ 0 := by
  obtain ⟨z,hz,he⟩ := h
  rw [he]
  exact mul_ne_zero hz (fun h => hb (e.injective (h.trans (map_zero e).symm)))

theorem Projected.point {P : ι → FourBranch K} {e : L →+* K} {r : FourKind}
    {a u v b : Fin 5} {i : ι} {p : (r.curveOver L).Point}
    (hp : Projected P e r a u v b i p) {y : Fin 5 → L} (hl : Lift P e y i)
    {x t : L} (hx : x = r.k*(y a/y b)^2) (ht : t = r.ell*y a*y u*y v/(y b)^3)
    (hs : (r.curveOver L).Nonsingular x t) : p = .some x t hs := by
  obtain ⟨X,Y,h,rfl,hX,hY⟩ := hp
  obtain ⟨z,hz,he⟩ := hl
  rw [Affine.Point.some.injEq]
  constructor
  · apply e.injective
    rw [hX,hx,he,he,mul_div_mul_left _ _ hz]
    simp
  · apply e.injective
    rw [hY,ht,he,he,he,he]
    simp only [map_div₀,map_mul,map_pow,map_natCast,mul_pow]
    rw [show (r.ell:K)*(z*e (y a))*(z*e (y u))*(z*e (y v)) =
      z^3*(r.ell*e (y a)*e (y u)*e (y v)) by ring,mul_div_mul_left _ _ (pow_ne_zero 3 hz)]

variable [Fintype ι] [DecidableEq L]

def degree : ℤ := ∑ i, mult P i

/-- The pushforward of the plane restriction for a quartet whose last
    coordinate is nonzero at every boundary image. Branch weights come
    from w, and contact orders from the same six series at each branch. -/
def PlanePush (e : L →+* K) : Prop :=
  ∀ (r : FourKind) (a u v b : Fin 5), FourWindow r a u v b →
    (∀ i, mult P i ≠ 0 → residue P i b ≠ 0) →
    ∃ p : ι → (r.curveOver L).Point,
      (∀ i, mult P i ≠ 0 → Projected P e r a u v b i (p i)) ∧
      Restriction (four P a u v b) (degree P)
        (∑ i, mult P i • p i) (fourExtend L r r.signPoint)

#print axioms Projected.point
end
end Buchi.S2.FourBranch
