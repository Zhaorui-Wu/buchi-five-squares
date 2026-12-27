import FourLocalCubic

namespace Buchi.S2.FourBranch
open FourContacts FourKind
noncomputable section
variable {K ι G : Type} [Field K] [CharZero K] [Fintype ι] [AddCommGroup G]
  (P : ι → FourBranch K)

def signed (T : G) (a b c d : Mark) : G := parity T a.2 b.2 c.2 d.2

def contact (P : ι → FourBranch K) (a b c d : Mark) (i : ι) : ℤ := (P i).quad a b c d
def intersection (a b c d : Mark) (i : ι) : ℤ :=
  ((P i).cubic a b c d).order.toNat

/-- The plane-curve intersection formula before allocating any of its
    local lengths to the five signs. A point q i is needed only at an
    actual intersection. -/
def PlaneSum (a b c d : Mark) (q : ι → G) (T : G) : Prop :=
  ∑ i, intersection P a b c d i • q i =
    (degree P - ∑ i, contact P a b c d i) • (-signed T a b c d)

def Hits (q : ι → G) (T : G) (a b c d : Mark) : Prop :=
  ∀ i, contact P a b c d i ≠ 0 → q i = signed T a b c d

theorem hits_sum {q : ι → G} {T : G} {a b c d : Mark} (h : Hits P q T a b c d) :
    ∑ i, contact P a b c d i • q i =
      (∑ i, contact P a b c d i) • signed T a b c d := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : contact P a b c d i = 0
  · simp [hi]
  · rw [h i hi]

theorem distribute (hm : Degree P (degree P)) (hq : MinorBound P)
    (hw : ∀ i, (P i).w ≠ 0)
    (p q : ι → G) (T : G) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (hs : PlaneSum P a b c d q T) (hp : ∀ i, mult P i ≠ 0 → q i = p i)
    (h₁ : Hits P q T (opp a) b c d) (h₂ : Hits P q T a (opp b) c d)
    (h₃ : Hits P q T a b (opp c) d) (h₄ : Hits P q T a b c (opp d))
    (h₅ : Hits P q T (opp a) (opp b) (opp c) (opp d)) :
    (∑ i, mult P i • p i) +
      ((∑ i, contact P (opp a) b c d i) • signed T (opp a) b c d +
      (∑ i, contact P a (opp b) c d i) • signed T a (opp b) c d +
      (∑ i, contact P a b (opp c) d i) • signed T a b (opp c) d +
      (∑ i, contact P a b c (opp d) i) • signed T a b c (opp d) +
      (∑ i, contact P (opp a) (opp b) (opp c) (opp d) i) •
        signed T (opp a) (opp b) (opp c) (opp d)) =
      (degree P - ∑ i, contact P a b c d i) • (-signed T a b c d) := by
  have he : ∑ i, mult P i • q i = ∑ i, mult P i • p i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : mult P i = 0
    · simp [hi]
    · rw [hp i hi]
  rw [← he,← hits_sum P h₁,← hits_sum P h₂,← hits_sum P h₃,← hits_sum P h₄,
    ← hits_sum P h₅,← (show _ = _ from hs)]
  simp only [intersection,contact,cubic_order P hm hq hw a b c d hab hac had hbc hbd hcd,
    add_zsmul,Finset.sum_add_distrib,add_assoc]

#print axioms distribute
end
end Buchi.S2.FourBranch
