import Joint
open Polynomial
namespace Buchi.S9
variable {S : Type} [CommRing S] {σ : S →+* S[X]} {d : ℕ}

theorem Fits.term {f : S[X]} (h : Fits σ d f) (i : ℕ) :
    (σ (f.coeff i)).natDegree ≤ d - i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hne
  have hi := h i j hne
  omega

/-- Unlike an ideal, this controls both each multiplier and each product. -/
def bounded (σ : S →+* S[X]) (s : Set S) (d : ℕ) : AddSubmonoid S :=
  AddSubmonoid.closure {x | ∃ g ∈ s, ∃ u : S, x = u * g ∧
    (σ u).natDegree + (σ g).natDegree ≤ d}

def derived (τ : S →+* S[X]) (s : Set S) (n : ℕ) : Set S :=
  {r | ∃ g ∈ s, ∃ i ≤ n, (τ g).coeff i = r}

theorem shift_bounded (τ : S →+* S[X])
    (comm : ∀ f, joint σ (τ f) = (σ f).map τ) (s : Set S)
    (n e : ℕ) (A : S[X]) (ha : Fits σ e A)
    {L : S} (hl : L ∈ bounded σ s d) :
    (A * τ L).coeff n ∈ bounded σ (derived τ s n) (e+d) := by
  unfold bounded at hl
  induction hl using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add, coeff_add]
    exact add_mem hx hy
  | mem x hx =>
    obtain ⟨g,hg,u,rfl,hdeg⟩ := hx
    rw [map_mul, ← mul_assoc, coeff_mul]
    apply sum_mem
    intro ij hij
    have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    apply AddSubmonoid.subset_closure
    refine ⟨(τ g).coeff ij.2, ⟨g, hg, ij.2, by omega, rfl⟩, _, rfl, ?_⟩
    have h₁ := (ha.mul (shift_degree σ τ comm u _ le_rfl)).term ij.1
    have h₂ := (shift_degree σ τ comm g _ le_rfl).term ij.2
    omega

#print axioms shift_bounded
end Buchi.S9
