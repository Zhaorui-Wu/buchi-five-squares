import OldFactor

open Polynomial
namespace Buchi.S11

variable {k : Type} [Field k] {B C : k[X][X]} {R : ℕ}

theorem factor_degree_lt (hb : B ≠ 0) (hd : C ∣ B)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i < R) :
    ∀ i ∈ C.support, (C.coeff i).natDegree + i < R := by
  have hr := db B.natDegree (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hb))
  have dc := S9.plane_factor_degree (R := R-1) hb hd
    (fun i hi => Nat.le_sub_one_of_lt (db i hi))
  exact fun i hi => (dc i hi).trans_lt (Nat.sub_lt (by omega) Nat.one_pos)

/-- Extract the full multiplicity of a prime divisor, including a divisor
    constant in the second variable. -/
theorem factor_remove (hb : B ≠ 0) (hc : Prime C) (hd : C ∣ B) :
    ∃ m : ℕ, 0 < m ∧ ∃ Q : k[X][X], B = C ^ m * Q ∧ ¬ C ∣ Q := by
  obtain ⟨m, Q, hq, he⟩ := WfDvdMonoid.max_power_factor hb hc.irreducible
  refine ⟨m, Nat.pos_of_ne_zero ?_, Q, he, hq⟩
  rintro rfl
  rw [he, pow_zero, one_mul] at hd
  exact hq hd

/-- For a nonvertical component both the multiplicity and the residual
    polynomial retain the strict degree cutoff of the original relation. -/
theorem factor_localization (hb : B ≠ 0) (hc : Prime C) (hd : C ∣ B)
    (dc : 0 < C.natDegree) (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i < R) :
    ∃ m : ℕ, 0 < m ∧ m < R ∧ ∃ Q : k[X][X], B = C ^ m * Q ∧ ¬ C ∣ Q ∧
      (∀ i ∈ Q.support, (Q.coeff i).natDegree + i < R) := by
  obtain ⟨m, hm, Q, he, hq⟩ := factor_remove hb hc hd
  refine ⟨m, hm, ?_, Q, he, hq, factor_degree_lt hb ⟨C ^ m, he.trans (mul_comm _ _)⟩ db⟩
  have hr := db B.natDegree (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hb))
  have h := natDegree_le_of_dvd (show C ^ m ∣ B from ⟨Q, he⟩) hb
  rw [natDegree_pow] at h
  exact (Nat.le_mul_of_pos_right m dc).trans_lt (h.trans_lt (by omega))

#print axioms factor_localization
end Buchi.S11
