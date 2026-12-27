import LatticeBase

namespace Buchi.S6.Lattice

/-- A disjoint array of rows counts its target exactly once. No finiteness
assumptions on the ambient types or nonemptiness of the rows are needed. -/
theorem sum_fibres_injOn {α β : Type*} (s : Finset α) (rows : α → ℕ) (cols : α → ℕ → ℕ)
    (t : Set β) (f : α → ℕ → ℕ → β)
    (hf : ∀ a ∈ s, ∀ m < rows a, ∀ n < cols a m, f a m n ∈ t)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, ∀ m n i j, n < cols a m → j < cols b i →
      f a m n = f b i j → a = b ∧ m = i ∧ n = j)
    (hsurj : ∀ z ∈ t, ∃ a ∈ s, ∃ m < rows a, ∃ n < cols a m, f a m n = z) :
    t.ncard = ∑ a ∈ s, ∑ m ∈ Finset.range (rows a), cols a m := by
  let u : Finset (Σ _a : α, Σ _m : ℕ, ℕ) :=
    s.sigma fun a => (Finset.range (rows a)).sigma fun m => Finset.range (cols a m)
  have hu (a : α) (m n : ℕ) :
      (⟨a, m, n⟩ : Σ _a : α, Σ _m : ℕ, ℕ) ∈ (u : Set _) ↔
      a ∈ s ∧ m < rows a ∧ n < cols a m := by
    simp only [Finset.mem_coe, u, Finset.mem_sigma, Finset.mem_range]
  have hcard : u.card = ∑ a ∈ s, ∑ m ∈ Finset.range (rows a), cols a m := by
    simp only [u, Finset.card_sigma, Finset.card_range]
  rw [← hcard, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun p _ => f p.1 p.2.1 p.2.2) ?_ ?_ ?_
  · rintro ⟨a, m, n⟩ h
    obtain ⟨ha, hm, hn⟩ := (hu a m n).mp h
    exact hf a ha m hm n hn
  · rintro ⟨a, m, n⟩ ⟨b, i, j⟩ h k he
    obtain ⟨ha, _, hn⟩ := (hu a m n).mp h
    obtain ⟨hb, _, hj⟩ := (hu b i j).mp k
    obtain ⟨rfl, rfl, rfl⟩ := hinj a ha b hb m n i j hn hj he
    rfl
  · intro z hz
    obtain ⟨a, ha, m, hm, n, hn, he⟩ := hsurj z hz
    exact ⟨⟨a, m, n⟩, (hu a m n).mpr ⟨ha, hm, hn⟩, he⟩

/-- Specialization to globally injective row and column coordinates. -/
theorem sum_fibres {α β : Type*} (s : Finset α) (rows : α → ℕ) (cols : α → ℕ → ℕ)
    (t : Set β) (f : α → ℕ → ℕ → β)
    (hf : ∀ a ∈ s, ∀ m < rows a, ∀ n < cols a m, f a m n ∈ t)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, ∀ m n i j, f a m n = f b i j → a = b ∧ m = i ∧ n = j)
    (hsurj : ∀ z ∈ t, ∃ a ∈ s, ∃ m < rows a, ∃ n < cols a m, f a m n = z) :
    t.ncard = ∑ a ∈ s, ∑ m ∈ Finset.range (rows a), cols a m :=
  sum_fibres_injOn s rows cols t f hf
    (fun a ha b hb m n i j _ _ => hinj a ha b hb m n i j) hsurj

/-- Section 6: fixing both positive-slot exponent arrays leaves a closed
triangle of available base exponents. Its raw width w may be negative. -/
theorem sum_total {α : Type*} (s : Finset α) (w : α → ℝ) (C d : ℝ) (X Y : α → ℝ)
    (hw : ∀ a ∈ s, w a = (C - X a - Y a) * d)
    {β : Type*} (t : Set β) (f : α → ℕ → ℕ → β)
    (hf : ∀ a ∈ s, ∀ m n : ℕ, (m : ℝ) + n ≤ w a → f a m n ∈ t)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, ∀ m n i j, f a m n = f b i j → a = b ∧ m = i ∧ n = j)
    (hsurj : ∀ z ∈ t, ∃ a ∈ s, ∃ m n : ℕ, (m : ℝ) + n ≤ w a ∧ f a m n = z) :
    t.ncard = ∑ a ∈ s, total C d (X a) (Y a) := by
  refine sum_fibres s (fun a => closedCount (w a)) (fun a m => closedCount (w a - m))
    t f ?_ hinj ?_ |>.trans ?_
  · intro a ha m _ n hn
    exact hf a ha m n (by linarith only [lt_closedCount.mp hn])
  · intro z hz
    obtain ⟨a, ha, m, n, h, he⟩ := hsurj z hz
    exact ⟨a, ha, m, lt_closedCount.mpr (by linarith only [h, Nat.cast_nonneg (α := ℝ) n]),
      n, lt_closedCount.mpr (by linarith only [h]), he⟩
  · exact Finset.sum_congr rfl fun a ha => by rw [hw a ha]; rfl

#print axioms sum_total
end Buchi.S6.Lattice
