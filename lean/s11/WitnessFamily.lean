import RemoveComponent

open Polynomial Buchi.S9
namespace Buchi.S11
noncomputable section
variable {k L S : Type} [Field k] [Field L] [CommRing S]

/-- Only witnesses of bounded degree, nonzero at the chosen evaluation.
The witness itself can use all slots. -/
def family (ι : k[X][X] →+* S) (σ : S →+* S[X]) (b : S →+* L) (s : Set S)
    (R N K P : ℕ) : Set k[X][X] :=
  {V | V ≠ 0 ∧ (∀ j ∈ V.support, (V.coeff j).natDegree + j ≤ R^28) ∧
    ∃ z : S, b z ≠ 0 ∧ (σ z).natDegree ≤ N*P ∧ z*ι V ∈ scaledSpan σ s (K*P)}

theorem scaled_subset {σ : S →+* S[X]} {s t : Set S} {d : ℕ} (h : s ⊆ t) :
    scaledSpan σ s d ≤ scaledSpan σ t d :=
  AddSubmonoid.closure_mono (by
    rintro _ ⟨g,hg,u,rfl,hu⟩
    exact ⟨g,h hg,u,rfl,hu⟩)

theorem first_mem {ι : k[X][X] →+* S} {σ : S →+* S[X]} {b : S →+* L} {s t : Set S}
    {R N K P d : ℕ} {V : k[X][X]} (h : s ⊆ t) (hd : d ≤ K)
    (hv : ι V ∈ scaledSpan σ s (d*P)) (hn : V ≠ 0)
    (dg : ∀ j ∈ V.support, (V.coeff j).natDegree + j ≤ R^28) :
    V ∈ family ι σ b t R N K P := by
  refine ⟨hn,dg,1,by simp,by simp,?_⟩
  rw [one_mul]
  exact scaled_mono (Nat.mul_le_mul_right P hd) (scaled_subset h hv)

/-- The filtered part of step two used by the moment test. -/
def stepTwo (σ : S →+* S[X]) (s : Set S) (T : S) (g K P : ℕ)
    (w : S → ℝ) (cap : ℝ) : Set S :=
  s ∪ {z | z ∈ scaledSpan σ (insert (T^g) s) (K*P) ∧
    (σ z).natDegree ≤ K*P ∧ w z ≤ cap}

#print axioms first_mem
end
end Buchi.S11
