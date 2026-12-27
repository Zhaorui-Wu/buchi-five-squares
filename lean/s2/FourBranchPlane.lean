import FourLocalLand

namespace Buchi.S2.FourBranch
open FourKind FourContacts
noncomputable section
variable {K ι G L : Type} [Field K] [CharZero K] [Fintype ι] [AddCommGroup G]
  (P : ι → FourBranch K)

/-- The branchwise intersection sum against the plane cubic, with the
    values of its map at the boundary and at five specified directions.
    There is no local-length or neighbor multiplicity assumption. -/
def PlaneLengths (i j k l : Fin 5) (p : ι → G) (T : G) : Prop :=
  ∀ s t u v : Bool, ∃ q : ι → G,
    PlaneSum P (i,s) (j,t) (k,u) (l,v) q T ∧
    (∀ n, mult P n ≠ 0 → q n = p n) ∧
    ∀ n, Directions (P n) (i,s) (j,t) (k,u) (l,v) (q n) T

theorem plane_restriction (hm : Degree P (degree P)) (hq : MinorBound P)
    (hw : ∀ n, (P n).w ≠ 0) (i j k l : Fin 5)
    (hab : i ≠ j) (hac : i ≠ k) (had : i ≠ l)
    (hbc : j ≠ k) (hbd : j ≠ l) (hcd : k ≠ l)
    {p : ι → G} {T : G} (hl : PlaneLengths P i j k l p T) :
    Restriction (four P i j k l) (degree P) (∑ n, mult P n • p n) T := by
  intro s t u v
  obtain ⟨q,hs,hp,hd⟩ := hl s t u v
  have he (n : ι) := directions_hit (P n) (i,s) (j,t) (k,u) (l,v) (q n) T
    hab hac had hbc hbd hcd (hd n)
  apply distribute P hm hq hw p q T (i,s) (j,t) (k,u) (l,v) hab hac had hbc hbd hcd hs hp
  · intro n hn
    apply (he n).1
    unfold contact at hn
    omega
  · intro n hn
    apply (he n).2.1
    unfold contact at hn
    omega
  · intro n hn
    apply (he n).2.2.1
    unfold contact at hn
    omega
  · intro n hn
    apply (he n).2.2.2.1
    unfold contact at hn
    omega
  · intro n hn
    apply (he n).2.2.2.2
    unfold contact at hn
    omega

variable [Field L] [CharZero L] [DecidableEq L] (e : L →+* K)

def PlaneSections : Prop :=
  ∀ (r : FourKind) (a u v b : Fin 5), FourWindow r a u v b →
    (∀ i, mult P i ≠ 0 → residue P i b ≠ 0) →
    ∃ p : ι → (r.curveOver L).Point,
      (∀ i, mult P i ≠ 0 → Projected P e r a u v b i (p i)) ∧
      PlaneLengths P a u v b p (fourExtend L r r.signPoint)

theorem plane_push (hm : Degree P (degree P)) (hq : MinorBound P)
    (hw : ∀ n, (P n).w ≠ 0) (hs : PlaneSections P e) : PlanePush P e := by
  intro r a u v b hr hb
  obtain ⟨p,hp,hl⟩ := hs r a u v b hr hb
  have h₁ : 1 < r.j := by cases r <;> decide
  have h₂ : r.j < r.last := by cases r <;> decide
  refine ⟨p,hp,plane_restriction P hm hq hw a u v b ?_ ?_ ?_ ?_ ?_ ?_ hl⟩ <;>
    rcases hr with h|h <;> omega

theorem branch_plane_exclude {τ : L →+* L} {y : Fin 5 → L} (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (hd : 0 < degree P) (hm : Degree P (degree P)) (hq : MinorBound P)
    (hw : ∀ n, (P n).w ≠ 0) (ho : Orbit P e τ y) (hs : PlaneSections P e) : False :=
  branch_exclude hτ fix hd hm ho (plane_push P e hm hq hw hs)

#print axioms branch_plane_exclude
end
end Buchi.S2.FourBranch
