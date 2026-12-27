import ApplySeven
import Mathlib

open Polynomial Buchi.S9
namespace Buchi.S11
noncomputable section

variable {k S φ : Type} [Field k] [CommRing S] [Algebra k S]

/-- Each factor position imposes a separate product space. Earlier null
vectors survive without having to pass the new tests. -/
def advance (N A D W : Submodule k S) (U : φ → S) : Submodule k S :=
  N ⊔ ((D ⊓ W) ⊓ ⨅ f, (Submodule.span k {U f} ⊔ A ⊔ N) * D)

theorem scaledSpan_product (σ : S →+* S[X]) (s : Set S) (V D : Submodule k S) (e : ℕ)
    (hs : ∀ g ∈ s, g ∈ V) (hD : ∀ v, (σ v).natDegree ≤ e → v ∈ D)
    {x : S} (hx : x ∈ scaledSpan σ s e) : x ∈ V * D := by
  unfold scaledSpan at hx
  induction hx using AddSubmonoid.closure_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mem x hx =>
    obtain ⟨g,hg,v,rfl,hv⟩ := hx
    exact Submodule.mul_mem_mul_rev (hs g hg) (hD v hv)

/-- At an active position use the paid representation. At a padding
position the factor 1 already generates every element of D. -/
theorem advance_paid (σ : S →+* S[X]) (s : Set S) (N A D W : Submodule k S)
    (U : φ → S) (u : S) (e : ℕ) (_h1 : (1:S) ∈ D)
    (hs : ∀ x ∈ s, x ∈ A ⊔ N) (hD : ∀ x, (σ x).natDegree ≤ e → x ∈ D)
    (hU : ∀ f, U f = 1 ∨ u ∈ Submodule.span k {U f} ⊔ A ⊔ N)
    {x : S} (hpay : x ∈ scaledSpan σ (insert u s) e) (hd : x ∈ D) (hw : x ∈ W) :
    x ∈ advance N A D W U := by
  refine Submodule.mem_sup_right ⟨⟨hd,hw⟩, (Submodule.mem_iInf _).mpr ?_⟩
  intro f
  rcases hU f with h | h
  · have hone : (1:S) ∈ Submodule.span k {U f} ⊔ A ⊔ N :=
      Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span
        (Set.mem_singleton_iff.mpr h.symm)))
    simpa only [one_mul] using Submodule.mul_mem_mul hone hd
  · refine scaledSpan_product σ _ _ D e ?_ hD hpay
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact h
    · rw [sup_assoc]
      exact Submodule.mem_sup_right (hs g hg)

/-- Actual divisor positions may be signed; unused positions are padded by 1. -/
theorem advance_signed (σ : S →+* S[X]) (s : Set S) (N A D W : Submodule k S)
    (U : φ → S) (u : S) (e : ℕ) (_h1 : (1:S) ∈ D)
    (hs : ∀ x ∈ s, x ∈ A ⊔ N) (hD : ∀ x, (σ x).natDegree ≤ e → x ∈ D)
    (hU : ∀ f, U f = 1 ∨ U f = u ∨ U f = -u)
    {x : S} (hpay : x ∈ scaledSpan σ (insert u s) e) (hd : x ∈ D) (hw : x ∈ W) :
    x ∈ advance N A D W U := by
  refine advance_paid σ s N A D W U u e _h1 hs hD ?_ hpay hd hw
  intro f
  rcases hU f with h | h
  · exact Or.inl h
  refine Or.inr (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
  have hf : U f ∈ Submodule.span k {U f} := Submodule.subset_span (Set.mem_singleton _)
  rcases h with h | h
  · exact h ▸ hf
  · rw [h] at hf ⊢
    simpa only [neg_neg] using Submodule.neg_mem _ hf

end
end Buchi.S11
