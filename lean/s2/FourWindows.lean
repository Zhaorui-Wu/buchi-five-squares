import FourPush

namespace Buchi.S2
open FourKind WeierstrassCurve

/-- The three rows, translated or read backwards inside the five terms. -/
abbrev FourWindow (r : FourKind) (a u v b : Fin 5) : Prop :=
  (u.val = a.val+1 ∧ v.val = a.val+r.j ∧ b.val = a.val+r.last) ∨
  (a.val = u.val+1 ∧ a.val = v.val+r.j ∧ a.val = b.val+r.last)

theorem window_omit (p : Fin 5) :
    ∃ a u v b : Fin 5, FourWindow (omitRow p) a u v b ∧
      a ≠ p ∧ u ≠ p ∧ v ≠ p ∧ b ≠ p := by
  fin_cases p
  · exact ⟨1,2,3,4,by decide⟩
  · exact ⟨4,3,2,0,by decide⟩
  · exact ⟨0,1,3,4,by decide⟩
  · exact ⟨0,1,2,4,by decide⟩
  · exact ⟨0,1,2,3,by decide⟩

variable {L : Type} [Field L] [CharZero L]

omit [CharZero L] in
theorem FourWindow.squares {r : FourKind} {a u v b : Fin 5}
    (hw : FourWindow r a u v b)
    (A B : L) (hB : B ≠ 0) (y : Fin 5 → L) (hy : ∀ i, y i ^ 2 = A + i.val*B) :
    ∃ t : L, t ≠ 0 ∧ y u ^ 2 = y a ^ 2 + t ∧ y v ^ 2 = y a ^ 2 + r.j*t ∧
      y b ^ 2 = y a ^ 2 + r.last*t := by
  rcases hw with ⟨hu,hv,hb⟩ | ⟨hu,hv,hb⟩
  · refine ⟨B,hB,?_⟩
    simp only [hy,hu,hv,hb,Nat.cast_add,Nat.cast_one]
    constructor <;> [ring; constructor <;> ring]
  · refine ⟨-B,neg_ne_zero.mpr hB,?_,?_,?_⟩
    · rw [hy,hy,hu,Nat.cast_add,Nat.cast_one]
      ring
    · rw [hy,hy,hv,Nat.cast_add]
      ring
    · rw [hy,hy,hb,Nat.cast_add]
      ring

variable [DecidableEq L]

/-- The only geometric data needed from each four-coordinate projection:
    contacts with the signed lines, satisfying (1) and the pushforward
    of (3). No assertion about either rationality or height is made. -/
def WindowRestrictions (τ : L →+* L) (y : Fin 5 → L) : Prop :=
  ∀ (r : FourKind) (a u v b : Fin 5), FourWindow r a u v b → y b ≠ 0 →
    PairRestriction τ r (r.k*(y a/y b)^2) (r.ell*y a*y u*y v/(y b)^3)

private theorem trace_zero (τ : L →+* L) : TraceSum τ 0 0 := by
  intro h h'
  refine ⟨1,0,by decide,?_⟩
  rw [one_zsmul,zero_zsmul]
  apply Affine.Point.add_of_Y_eq (map_zero τ).symm
  norm_num [Affine.negY,traceCurve,curve,baseChange,WeierstrassCurve.map]

theorem WindowRestrictions.consecutive_trace {τ : L →+* L} {y : Fin 5 → L}
    (hr : WindowRestrictions τ y) (a u v b : Fin 5) (hw : FourWindow consecutive a u v b) :
    TraceSum τ (2*(y a/y b)^2) (6*y a*y u*y v/(y b)^3) := by
  by_cases hb : y b = 0
  · simpa [hb] using trace_zero τ
  simpa [k,ell] using (hr consecutive a u v b hw hb).trace

#print axioms WindowRestrictions.consecutive_trace
end Buchi.S2
