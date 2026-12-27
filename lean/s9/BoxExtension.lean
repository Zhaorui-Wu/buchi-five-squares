import BoxToJets
import DescendWitness

open MvPolynomial
namespace Buchi.S9

variable {k K J σ : Type} [Field k] [Field K]
    {H : MvPolynomial σ k} {w : σ → ℕ} {c : ℕ} {S : Set σ}
    {U : J → MvPolynomial σ k} {u : J → ℕ}

theorem extend_grade (f : k →+* K) (h : IsWeightedHomogeneous w H c) :
    IsWeightedHomogeneous w (map f H) c := by
  intro b hb
  exact h (mem_support_iff.mp (support_map_subset f H (mem_support_iff.mpr hb)))

theorem extend_support (f : k →+* K) (h : H ∈ supported k S) :
    map f H ∈ supported K S := by
  exact mem_supported.mpr (fun _ hi => mem_supported.mp h (vars_map H f hi))

/-- Coefficient extension is used only inside the proof of the determinant.
    The two possible charge bounds both descend unchanged. -/
theorem witness_via_extension (K : Type) [Field K] [Algebra k K]
    (B : ℕ → Prop) (hc : IsWeightedHomogeneous w H c)
    (ht : H ∈ supported k S) (hu : ∀ j, IsWeightedHomogeneous w (U j) (u j))
    (make : IsWeightedHomogeneous w (map (algebraMap k K) H) c →
      map (algebraMap k K) H ∈ supported K S →
      (∀ j, IsWeightedHomogeneous w (map (algebraMap k K) (U j)) (u j)) →
      ∃ n, Witness w S (map (algebraMap k K) H) c
        (fun j => map (algebraMap k K) (U j)) u n ∧ B n) :
    ∃ n, Witness w S H c U u n ∧ B n := by
  obtain ⟨n,hw,hn⟩ := make (extend_grade _ hc) (extend_support _ ht)
    (fun j => extend_grade _ (hu j))
  exact ⟨n,descend_witness hw,hn⟩

#print axioms witness_via_extension
end Buchi.S9
