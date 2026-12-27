import FourOver
import FourPlaneArc
import FourFiber

open WeierstrassCurve PowerSeries
namespace Buchi.S2.FourKind
open FourBranch PlaneBalance
open scoped Classical
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] {r : FourKind}

omit [CharZero K] in
theorem Lift.at_zero {u v w x y : K⟦X⟧} (h : Lift r u v w x y) :
    Lift r u.constantCoeff v.constantCoeff w.constantCoeff x.constantCoeff y.constantCoeff where
  hx := by simpa only [map_mul,map_pow,map_natCast] using congrArg constantCoeff h.hx
  hy := by simpa only [map_mul,map_natCast] using congrArg constantCoeff h.hy
  hv := by simpa only [map_mul,map_pow,map_add,map_natCast] using congrArg constantCoeff h.hv
  hw := by simpa only [map_mul,map_pow,map_add,map_natCast] using congrArg constantCoeff h.hw

variable {R : Type} [CommRing R] {u v w x y : R}

theorem Lift.deckB (h : Lift r u v w x y) : Lift r u (-v) (-w) x y :=
  ⟨h.hx, by simp [h.hy],by simpa only [neg_sq] using h.hv,by simpa only [neg_sq] using h.hw⟩

theorem Lift.deckC (h : Lift r u v w x y) : Lift r (-u) v (-w) x y :=
  ⟨by simpa only [neg_sq] using h.hx, by simp [h.hy], h.hv, by simpa only [neg_sq] using h.hw⟩

theorem Lift.deckD (h : Lift r u v w x y) : Lift r (-u) (-v) w x y :=
  ⟨by simpa only [neg_sq] using h.hx, by simp [h.hy], by simpa only [neg_sq] using h.hv, h.hw⟩

variable [Fintype ι]

def liftWeight (k : ℕ) (center : K → K → K → Prop) (n : ι → ℕ)
    (covers : ι → K → K → K → Prop) (u v w : K) : ℕ :=
  (if center u v w then k else 0) + ∑ i with covers i u v w, n i

private theorem four_indicator {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] (n : ℕ) (h : a ∨ b ∨ c ∨ d) :
    n ≤ (if a then n else 0) + (if b then n else 0) +
        (if c then n else 0) + (if d then n else 0) := by
  split_ifs <;> first | omega | tauto

private theorem fourCover {u v w x y : K} (h : Lift r u v w x y)
    (hs : (r.curveOver K).Nonsingular x y) {C : K → K → K → Prop}
    (hv : ∃ a b c : K, C a b c ∧ Over r a b c (.some _ _ hs)) :
    C u v w ∨ C u (-v) (-w) ∨ C (-u) v (-w) ∨ C (-u) (-v) w := by
  obtain ⟨a,b,c,hc,x',y',hs',he,hl⟩ := hv
  rw [Affine.Point.some.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rcases h.fiber hl with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals tauto

variable [DecidableEq K]

theorem liftWeight_le {u v w x y : K} (h : Lift r u v w x y)
    (hs : (r.curveOver K).Nonsingular x y)
    (k : ℕ) (T : (r.curveOver K).Point) (n : ι → ℕ) (q : ι → (r.curveOver K).Point)
    (C : K → K → K → Prop) (D : ι → K → K → K → Prop)
    (hc : ∃ a b c : K, C a b c ∧ Over r a b c T)
    (hd : ∀ i, n i ≠ 0 → ∃ a b c : K, D i a b c ∧ Over r a b c (q i)) :
    weight k T n q (.some _ _ hs) ≤ liftWeight k C n D u v w +
      liftWeight k C n D u (-v) (-w) + liftWeight k C n D (-u) v (-w) +
      liftWeight k C n D (-u) (-v) w := by
  unfold weight liftWeight
  simp only [Finset.sum_filter]
  have shuffle (a b c d e f g l : ℕ) :
      (a+b)+(c+d)+(e+f)+(g+l) = (a+c+e+g)+(b+d+f+l) := by omega
  rw [shuffle]
  apply Nat.add_le_add
  · split
    · rename_i he
      rw [he] at hc
      exact four_indicator k (fourCover h hs hc)
    · exact Nat.zero_le _
  · simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i he
      by_cases hn : n i = 0
      · simp [hn]
      have hi := hd i hn
      rw [he] at hi
      exact four_indicator _ (fourCover h hs hi)
    · exact Nat.zero_le _

#print axioms liftWeight_le

theorem deck_van {u v w x y : K⟦X⟧} (h : Lift r u v w x y)
    (hs : (r.curveOver K).Nonsingular x.constantCoeff y.constantCoeff)
    (k : ℕ) (T : (r.curveOver K).Point) (n : ι → ℕ) (q : ι → (r.curveOver K).Point)
    (C : K → K → K → Prop) (D : ι → K → K → K → Prop)
    (hc : ∃ a b c : K, C a b c ∧ Over r a b c T)
    (hd : ∀ i, n i ≠ 0 → ∃ a b c : K, D i a b c ∧ Over r a b c (q i))
    (G : Ternary K)
    (hv : ∀ a b c : K⟦X⟧, Lift r a b c x y →
      Van (MvPolynomial.aeval ![a,b,c] G)
        (liftWeight k C n D a.constantCoeff b.constantCoeff c.constantCoeff)) :
    Van (MvPolynomial.aeval ![u,v,w] (deckProduct G)) (weight k T n q (.some _ _ hs)) := by
  rw [eval_deckProduct]
  apply Van.weaken ((((hv _ _ _ h).mul (hv _ _ _ h.deckB)).mul (hv _ _ _ h.deckC)).mul
    (hv _ _ _ h.deckD))
  simp only [map_neg]
  exact liftWeight_le h.at_zero hs k T n q C D hc hd

#print axioms deck_van
end
end Buchi.S2.FourKind
