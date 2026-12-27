import SecondBudget

open Polynomial
namespace Buchi.S9

variable {S ι : Type} [CommRing S] {σ : S →+* S[X]} {s : Set S} {d : ℕ}
    {w : ι → ℕ} (δ : S →+* MvPolynomial ι S)

/-- Coefficients of translated generators up to weighted order n. -/
def mvDerived (w : ι → ℕ) (s : Set S) (n : ℕ) : Set S :=
  {r | ∃ g ∈ s, ∃ i : ι →₀ ℕ, Finsupp.weight w i ≤ n ∧ (δ g).coeff i = r}

theorem vertical_coeff_degree (comm : ∀ f, slotScale σ w (δ f) = (σ f).map δ)
    (f : S) (i : ι →₀ ℕ) : (σ ((δ f).coeff i)).natDegree ≤ (σ f).natDegree := by
  refine (slotScale_coeff_bound σ w (δ f) i (σ f).natDegree ?_).trans (Nat.sub_le _ _)
  rw [comm]
  exact natDegree_map_le

variable (hδ : ∀ f i, (σ ((δ f).coeff i)).natDegree ≤ (σ f).natDegree) {U F : S}
include hδ

/-- Each summand uses a translated generator at most as heavy as the
    requested index, with both multiplier and generator still in budget. -/
theorem vertical_bounded (h : U ∈ bounded σ s d) (i : ι →₀ ℕ) {n : ℕ}
    (hi : Finsupp.weight w i ≤ n) :
    (δ U).coeff i ∈ bounded σ (mvDerived δ w s n) d := by
  classical
  unfold bounded at h
  induction h using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem hx hy
  | mem x hx =>
    obtain ⟨g, hg, u, rfl, hd⟩ := hx
    rw [map_mul, MvPolynomial.coeff_mul]
    apply sum_mem
    intro ij hij
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, map_add] at hi
    apply AddSubmonoid.subset_closure
    exact ⟨_, ⟨g, hg, ij.2, (Nat.le_add_left _ _).trans hi, rfl⟩, _, rfl,
      (Nat.add_le_add (hδ u ij.1) (hδ g ij.2)).trans hd⟩

/-- Vertical translation fixes the equation, so coefficient extraction
    also preserves the relation modulo that equation. -/
theorem vertical_row (hf : δ F = MvPolynomial.C F) (h : RowMod σ s d F U)
    (i : ι →₀ ℕ) {n : ℕ} (hi : Finsupp.weight w i ≤ n) :
    RowMod σ (mvDerived δ w s n) d F ((δ U).coeff i) := by
  obtain ⟨L, hl, W, hw⟩ := h
  refine ⟨_, vertical_bounded δ hδ hl i hi, (δ W).coeff i, ?_⟩
  rw [← MvPolynomial.coeff_sub, ← map_sub, hw, map_mul, hf, MvPolynomial.coeff_C_mul]

#print axioms vertical_coeff_degree
#print axioms vertical_row
end Buchi.S9
