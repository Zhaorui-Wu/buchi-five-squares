import TriWeight

open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6
noncomputable section

local notation "Tag" => (Σ _ : XY →₀ ℕ, ℕ)

private def triKey (p : ℕ) (x : Tag) : ℕᵒᵈ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (OrderDual.toDual (triDeg p x.1), toLex (x.2,(Countable.exists_injective_nat Tag).choose x))

private theorem triKey_inj (p : ℕ) : Function.Injective (triKey p) :=
  fun _ _ h => (Countable.exists_injective_nat Tag).choose_spec
    (congrArg (fun z => (ofLex (ofLex z).2).2) h)

/-- Compare decreasing positive V-energy, then increasing U₀ exponent.
An arbitrary well order is used only for the remaining ties. -/
abbrev triOrder (p : ℕ) : LinearOrder Tag := LinearOrder.lift' (triKey p) (triKey_inj p)

theorem tri_compare (p : ℕ) (a b : XY →₀ ℕ) (u v : ℕ)
    (hlt : @LT.lt Tag (triOrder p).toLT ⟨b,v⟩ ⟨a,u⟩) :
    triDeg p a < triDeg p b ∨
    (triDeg p a = triDeg p b ∧ (v < u ∨ b ≠ a)) := by
  change triKey p ⟨b,v⟩ < triKey p ⟨a,u⟩ at hlt
  rw [triKey,triKey,Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with h|⟨he,ht⟩
  · exact Or.inl h
  change triDeg p b = triDeg p a at he
  refine Or.inr ⟨he.symm, ?_⟩
  rcases Prod.Lex.toLex_lt_toLex.mp ht with h|⟨hu,h⟩
  · exact Or.inl h
  change v = u at hu
  right
  rintro rfl
  subst v
  exact lt_irrefl _ h

#print axioms tri_compare
end
end Buchi.S6
