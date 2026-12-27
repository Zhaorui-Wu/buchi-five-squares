import FirstProjection

open Polynomial
namespace Buchi.S9

variable {S : Type} [CommRing S] {σ : S →+* S[X]} {s : Set S} {d e b : ℕ}

/-- Charge the degree of an extra multiplier to every summand. -/
theorem bounded_mul_left {u x : S} (du : (σ u).natDegree ≤ d)
    (hx : x ∈ bounded σ s e) : u * x ∈ bounded σ s (d + e) := by
  unfold bounded at hx
  induction hx using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | mem x hx =>
    obtain ⟨g, hg, v, rfl, hv⟩ := hx
    rw [← mul_assoc]
    apply AddSubmonoid.subset_closure
    refine ⟨g, hg, u * v, rfl, ?_⟩
    rw [map_mul]
    exact (Nat.add_le_add_right natDegree_mul_le _).trans
      (by rw [add_assoc]; exact Nat.add_le_add du hv)

variable {Q L C W B V : S}

/-- §9, restoration of multiplicity. The difference of powers accounts for
    all the terms containing L; the last term uses the old relation B. -/
theorem restore_multiplicity (hq : Q = L + C * W) (hb : B = C ^ b * V)
    (hl : L ∈ bounded σ s d) (hB : B ∈ bounded σ s e)
    (dq : (σ Q).natDegree ≤ d) (dw : (σ W).natDegree ≤ d)
    (dv : (σ V).natDegree ≤ e) : V * Q ^ b ∈ bounded σ s (e + b * d) := by
  have dcw : (σ (C * W)).natDegree ≤ d := by
    rw [← sub_eq_iff_eq_add'.mpr hq, map_sub]
    exact (natDegree_sub_le _ _).trans (max_le dq (bounded_degree σ s d hl))
  have diff (n : ℕ) : Q ^ n - (C * W) ^ n ∈ bounded σ s (n * d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have dn : (σ ((C * W) ^ n)).natDegree ≤ n * d := by
        rw [map_pow]
        exact natDegree_pow_le_of_le n dcw
      have he : Q ^ (n+1) - (C * W) ^ (n+1) =
          Q * (Q ^ n - (C * W) ^ n) + (C * W) ^ n * L := by
        rw [pow_succ, pow_succ, hq]
        ring
      rw [he, Nat.succ_mul]
      apply add_mem
      · rw [add_comm]
        exact bounded_mul_left dq ih
      · exact bounded_mul_left dn hl
  have dp : (σ (W ^ b)).natDegree ≤ b * d := by
    rw [map_pow]
    exact natDegree_pow_le_of_le b dw
  have he : V * Q ^ b = V * (Q ^ b - (C * W) ^ b) + W ^ b * B := by
    rw [hb, mul_pow]
    ring
  rw [he]
  refine add_mem (bounded_mul_left dv (diff b)) ?_
  rw [add_comm]
  exact bounded_mul_left dp hB

theorem restore_not_dvd (hc : Prime C) (hv : ¬ C ∣ V) (hq : ¬ C ∣ Q)
    (b : ℕ) : ¬ C ∣ V * Q ^ b :=
  fun h => (hc.dvd_or_dvd h).elim hv (fun h' => hq (hc.dvd_of_dvd_pow h'))

#print axioms restore_multiplicity
#print axioms restore_not_dvd
end Buchi.S9
