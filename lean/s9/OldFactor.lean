import Joint

open Polynomial
namespace Buchi.S9

variable {k : Type} [Field k] {B : k[X][X]} {R : ℕ}

/-- Send x^j y^i to y^i t^(j+i). The y coefficient isolates the leading
    term in the i-th row, so it cannot cancel with another row. -/
private theorem joint_top {i : ℕ} (hi : i ∈ B.support) :
    (joint (mapRingHom (C : k →+* k[X])) B).coeff
      ((B.coeff i).natDegree + i) ≠ 0 := by
  intro hz
  have h := congrArg (fun g : k[X][X] => g.coeff i) hz
  rw [joint_coeff, coe_mapRingHom, coeff_map, coeff_zero, C_eq_zero] at h
  exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi) h

/-- Total degree of a nonzero plane polynomial bounds that of every factor. -/
theorem plane_factor_degree {V : k[X][X]} (hB : B ≠ 0) (hv : V ∣ B)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R) :
    ∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R := by
  let σ := mapRingHom (C : k →+* k[X])
  have hn : joint σ B ≠ 0 := by
    intro hz
    apply joint_top (mem_support_iff.mpr (show B.coeff B.natDegree ≠ 0 from
      leadingCoeff_ne_zero.mpr hB))
    rw [show joint (mapRingHom (C : k →+* k[X])) B = 0 from hz, coeff_zero]
  have hd : (joint σ B).natDegree ≤ R := by
    rw [B.as_sum_support_C_mul_X_pow, map_sum]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hc : joint σ (C (B.coeff i)) = (σ (B.coeff i)).map C := by simp [joint]
    have hx : joint σ X = C X * X := by simp [joint]
    rw [map_mul, map_pow, hc, hx]
    have hp : ((C X * X : k[X][X][X]) ^ i).natDegree ≤ i := by simp
    exact natDegree_mul_le.trans
      ((Nat.add_le_add (natDegree_map_le.trans natDegree_map_le) hp).trans (db i hi))
  intro i hi
  exact (le_natDegree_of_ne_zero (joint_top hi)).trans
    ((natDegree_le_of_dvd (map_dvd (joint σ) hv) hn).trans hd)

/-- Remove the whole power of C from the old relation before restoration. -/
theorem old_factor {C : k[X][X]} (hB : B ≠ 0) (hc : Prime C)
    (dc : 0 < C.natDegree) (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R) :
    ∃ b ≤ R, ∃ V : k[X][X], B = C ^ b * V ∧ ¬ C ∣ V ∧
      (∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R) := by
  obtain ⟨b, V, hv, he⟩ := WfDvdMonoid.max_power_factor hB hc.irreducible
  have hd := natDegree_le_of_dvd (show C ^ b ∣ B from ⟨V, he⟩) hB
  rw [natDegree_pow] at hd
  have hb := db B.natDegree (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hB))
  refine ⟨b, (Nat.le_mul_of_pos_right b dc).trans (hd.trans (by omega)), V, he, hv, ?_⟩
  exact plane_factor_degree hB ⟨C ^ b, he.trans (mul_comm _ _)⟩ db

#print axioms old_factor
end Buchi.S9
