import Cartier
import Mathlib.Tactic.Ring

/-! The common contraction for §9.1 and §9.5. -/
open MvPolynomial
namespace Buchi.S9
noncomputable section
variable {σ K : Type*} [Field K] (p : ℕ) [ExpChar K p] [PerfectRing K p]
  {Q C : MvPolynomial σ K} {I : Ideal (MvPolynomial σ K)}
  {d c ρ k : ℕ} {w : σ → ℕ} {S : Set σ}

/-- The selected section of Q^M C^(q-1) survives modulo C, stays in the
    designated coordinate ring, and has the contracted weight bound. -/
theorem contractSections (a M : ℕ)
    (hC : Prime C) (hn : ¬ C ∣ Q)
    (hd : IsWeightedHomogeneous w Q d) (hc : IsWeightedHomogeneous w C c)
    (hs : Q ∈ supported K S) (ht : C ∈ supported K S)
    (hM : ρ * M ≤ k * p^a)
    (hmem : Q ^ M * C ^ (p^a - 1) ∈ Ideal.map (iterateFrobenius _ p a) I) :
    ∃ (G : MvPolynomial σ K) (n : ℕ), ¬ C ∣ G ∧ G ∈ I ∧ G ∈ supported K S ∧
      IsWeightedHomogeneous w G n ∧ ρ * n ≤ k * d + ρ * c := by
  have hq := pow_pos (expChar_pos K p) a
  have hdiv : ¬ C^(p^a) ∣ Q ^ M * C ^ (p^a - 1) := by
    intro h
    have h' : C ^ (p^a-1) * C ∣ C ^ (p^a-1) * Q^M := by
      rw [← pow_succ, Nat.sub_add_cancel hq, mul_comm _ (Q^M)]
      exact h
    exact hn (hC.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _ hC.ne_zero)).mp h'))
  obtain ⟨r,hr,hu⟩ := sectionQ_survives p a hdiv
  obtain ⟨n,hg,he⟩ := sectionQ_weight p a ((hd.pow M).mul (hc.pow (p^a-1)))
    (show sectionQ p a r (Q ^ M * C ^ (p^a-1)) ≠ 0 from fun hz => hu (by rw [hz]; exact dvd_zero _))
  refine ⟨_,n,hu,sectionQ_mem p a r hr I hmem, sectionQ_supported p a r
    (mul_mem (pow_mem hs _) (pow_mem ht _)),hg,?_⟩
  simp only [smul_eq_mul] at he
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    p^a * (ρ*n) = ρ * (p^a * n) := by ring
    _ ≤ ρ * (M * d + (p^a-1)*c) := Nat.mul_le_mul_left ρ
      ((Nat.le_add_right ..).trans_eq he)
    _ = ρ * M * d + ρ * ((p^a-1)*c) := by ring
    _ ≤ k * p^a * d + ρ * (p^a*c) := Nat.add_le_add
      (Nat.mul_le_mul_right d hM)
      (Nat.mul_le_mul_left ρ (Nat.mul_le_mul_right c (Nat.sub_le ..)))
    _ = p^a * (k*d + ρ*c) := by ring

#print axioms contractSections
end
end Buchi.S9
