import ApplySeven

open Polynomial Buchi.S9
namespace Buchi.S11

variable {k S : Type} [Field k] [CommRing S] (p : ℕ)
    (φ : PairSlots k 21 →+* S) (σ : S →+* S[X])
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
include hφ

/-- Both plane coordinates have cost at most P after the powered substitution. -/
theorem powered_degree_le (F : k[X][X]) (R : ℕ)
    (hd : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ R) :
    (σ (φ (poweredPlane k p F))).natDegree ≤ R*p^21 :=
  (hφ _).trans (planeLift_degree p F R hd)

theorem powered_degree (F : k[X][X]) (R : ℕ)
    (hd : ∀ i ∈ F.support, (F.coeff i).natDegree + i < R) :
    (σ (φ (poweredPlane k p F))).natDegree ≤ R*p^21 :=
  powered_degree_le p φ σ hφ F R (fun i hi => (hd i hi).le)

theorem powered_X_degree :
    (σ (φ (poweredPlane k p X))).natDegree ≤ p^21 := by
  simpa only [one_mul] using powered_degree_le p φ σ hφ X 1 (by simp)

theorem powered_C_degree (c : k) :
    (σ (φ (poweredPlane k p (C (C c))))).natDegree ≤ 0 := by
  have hd (i : ℕ) (hi : i ∈ (C (C c)).support) :
      ((C (C c)).coeff i).natDegree + i ≤ 0 := by
    have hz := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
    rw [natDegree_C] at hz
    simp [Nat.eq_zero_of_le_zero hz]
  simpa only [zero_mul] using powered_degree_le p φ σ hφ _ 0 hd

#print axioms powered_degree
#print axioms powered_X_degree
#print axioms powered_C_degree
end Buchi.S11
