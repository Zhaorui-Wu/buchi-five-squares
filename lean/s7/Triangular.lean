import Mathlib
open Polynomial
namespace Buchi.Witt
noncomputable section
variable {S I : Type} [CommRing S] (σ : S →+* S[X]) (N : Set S)

/-- Bounded multipliers on a null space N, not arbitrary ideal membership. -/
def paid (b : ℕ) : AddSubgroup S :=
  AddSubgroup.closure {x | ∃ g ∈ N, ∃ u : S, x = u * g ∧ (σ u).natDegree ≤ b}

theorem extend {a b : ℕ} {u x : S} (hu : (σ u).natDegree + a ≤ b)
    (hx : x ∈ paid σ N a) : u*x ∈ paid σ N b := by
  unfold paid at hx
  induction hx using AddSubgroup.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact neg_mem hx
  | mem x hx =>
    obtain ⟨g,hg,v,rfl,hv⟩ := hx
    apply AddSubgroup.subset_closure
    refine ⟨g,hg,u*v,(mul_assoc _ _ _).symm,?_⟩
    rw [map_mul]
    exact natDegree_mul_le.trans (by omega)

/-- Finite triangular inversion without denominators. Only rows of
    admissible charge are indexed by I. Each off-diagonal pays the
    auxiliary weight difference, so the cost telescopes. -/
theorem triangular (q : I → ℕ) (low : I → Finset I) (H E : I → S) (pi0 : S)
    (c : I → I → S) (hp : (σ pi0).natDegree ≤ 10)
    (hh : ∀ i, H i ∈ N)
    (hc : ∀ i, ∀ j ∈ low i, q j < q i ∧
      (σ (c i j)).natDegree ≤ 1010 * (q i - q j))
    (h : ∀ i, E i + ∑ j ∈ low i, c i j * E j = pi0^(q i) * H i) :
    ∀ i, E i ∈ paid σ N (1010 * q i) := by
  intro i
  induction i using (measure q).wf.induction with
  | h i ih =>
    rw [eq_sub_of_add_eq (h i)]
    apply sub_mem
    · apply AddSubgroup.subset_closure
      refine ⟨H i, hh i, _, rfl, ?_⟩
      rw [map_pow]
      exact (natDegree_pow_le_of_le _ hp).trans (by omega)
    · apply sum_mem
      intro j hj
      obtain ⟨hs, hd⟩ := hc i j hj
      exact extend σ N (a := 1010 * q j) (by omega) (ih j hs)

#print axioms triangular
end
end Buchi.Witt
