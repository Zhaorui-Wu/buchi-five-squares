import Bounds

namespace BuchiS8

abbrev Slot := Fin 3 × Fin 22
abbrev Support := Slot → Prop

def rank (x : Slot) : Nat := 21 * x.1.val + (21 - x.2.val)
def keep (t : Nat) (x : Slot) : Prop := x.2.val = 0 ∨ t ≤ rank x
def downward (S : Support) : Prop :=
  ∀ x y : Slot, S x → y.1 = x.1 → y.2.val ≤ x.2.val → S y
def dropOne (S : Support) (y x : Slot) := S x ∧ x ≠ y

-- For a support, exhibit an enumeration without repetitions of its complement.
def missing (S : Support) (d : Nat) : Prop :=
  ∃ f : Fin d → Slot, (∀ i j, f i = f j → i = j) ∧
    ∀ x, ¬ S x ↔ ∃ i, f i = x

def pick (i : Nat) (h : i < 42) : Slot :=
  (⟨i / 21, by omega⟩, ⟨21 - i % 21, by omega⟩)

theorem pickSpec (i : Nat) (h : i < 42) :
    (pick i h).2.val ≠ 0 ∧ rank (pick i h) = i := by
  simp only [rank, pick]
  omega

theorem pickUnique {i : Nat} (h : i < 42) (x : Slot)
    (hx : x.2.val ≠ 0) (hi : rank x = i) : x = pick i h := by
  unfold rank at hi
  apply Prod.ext <;> apply Fin.ext <;> simp only [pick] <;> omega

theorem countMissing (t : Nat) (ht : t ≤ 42) : missing (keep t) t := by
  refine ⟨fun i => pick i.val (by omega), ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact (pickSpec i.val (by omega)).2.symm.trans
      ((congrArg rank hij).trans (pickSpec j.val (by omega)).2)
  · intro x
    constructor
    · intro h
      have hx : x.2.val ≠ 0 := fun e => h (.inl e)
      have hr : rank x < t := Nat.lt_of_not_ge (fun e => h (.inr e))
      exact ⟨⟨rank x, hr⟩, (pickUnique (by omega : rank x < 42) x hx rfl).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨hpos, hr⟩ := pickSpec i.val (by omega)
      intro h
      exact h.elim hpos (fun e => Nat.not_le_of_lt i.isLt (hr ▸ e))

theorem closed (t : Nat) : downward (keep t) := by
  intro x y hx hy hle
  unfold keep rank at *
  rw [hy]
  omega

theorem next (t : Nat) (ht : t < 42) :
    keep (t+1) = dropOne (keep t) (pick t ht) := by
  funext x
  apply propext
  obtain ⟨hpos, hr⟩ := pickSpec t ht
  unfold dropOne keep
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    intro e
    rw [e] at h
    omega
  · rintro ⟨h, hne⟩
    by_cases hb : x.2.val = 0
    · exact .inl hb
    have hr' : rank x ≠ t := fun he => hne (pickUnique ht x hb he)
    omega

theorem thirdIntact (t : Nat) (ht : t ≤ 42) (j : Fin 22) : keep t (2, j) := by
  right
  change t ≤ 21 * 2 + (21 - j.val)
  omega

theorem finish (x : Slot) : keep 42 x ↔ x.2.val = 0 ∨ x.1.val = 2 := by
  unfold keep rank
  omega

-- Conditional orchestration only: H is supported existence at normalized
-- order c. Pow and Out take normalized order but RAW degree bounds.
theorem pipeline (p : Nat) (hp : R < p)
    (H : Support → Nat → Prop) (Pow : Support → Nat → Nat → Nat → Prop)
    (Out : Support → Nat → Nat → Prop)
    (start : H (fun _ => True) 0)
    (remove : ∀ S y c d, downward S → y.2.val ≠ 0 → missing S d →
      sizes delta₀ e₀ → fact d * e₀^(d+1) ≤ p →
      H S c → H (dropOne S y) (c + 2 * delta₀))
    (power : ∀ S c d, downward S → missing S d → sizes delta₁ e₁ → H S c →
      ∃ ρ, 0 < ρ ∧ Pow S (c + delta₁) ρ (gamma * fact d * e₁^d * ρ * p^21))
    (contract : ∀ S c ρ b, 0 < ρ → Pow S c ρ (b * ρ) → Out S c ((3 * 22 + 2) * b)) :
    Out (keep 42) cost (kappa * p^21) := by
  have steps : ∀ t, t ≤ 42 → H (keep t) (2 * t * delta₀) := by
    intro t
    induction t with
    | zero =>
      intro _
      have e : keep 0 = fun _ => True := by
        funext x
        exact propext ⟨fun _ => trivial, fun _ => .inr (Nat.zero_le _)⟩
      simpa [e] using start
    | succ t ih =>
      intro ht
      rw [next t ht, Nat.mul_succ, Nat.add_mul]
      exact remove _ _ _ t (closed t) (pickSpec t ht).1
        (countMissing t (by omega)) twoRegimes.1 (removalCost t p ht hp) (ih (by omega))
  obtain ⟨ρ, hρ, hpow⟩ := power _ _ 42 (closed 42) (countMissing 42 (by decide))
    twoRegimes.2 (steps 42 (by decide))
  rw [Nat.mul_right_comm _ ρ] at hpow
  simpa only [kappa, cost, Nat.mul_assoc] using contract _ _ _ _ hρ hpow

#print axioms pipeline
#print axioms finish

end BuchiS8
