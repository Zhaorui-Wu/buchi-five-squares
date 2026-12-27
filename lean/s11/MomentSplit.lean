import Mathlib

open Polynomial
namespace Buchi.S11
variable {k : Type} [Field k]

/-- Split off the value at the shifted first coordinate. -/
theorem moment_split (F : k[X][X]) (i : k) :
    ∃ A : k[X][X], F = F.map (C.comp (evalRingHom i)) + C (X - C i) * A := by
  have hd : C (X - C i) ∣ F - F.map (C.comp (evalRingHom i)) := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [coeff_sub,coeff_map,dvd_iff_isRoot]
    simp [IsRoot]
  obtain ⟨A,hA⟩ := hd
  exact ⟨A,sub_eq_iff_eq_add'.mp hA⟩

/-- Each coefficient of the quotient in Y costs no more in X than the
    corresponding coefficient of F. No small bound on its total degree is needed. -/
theorem moment_split_bound (F : k[X][X]) (i : k) (R : ℕ)
    (hd : ∀ j ∈ F.support, (F.coeff j).natDegree + j < R) :
    ∃ A : k[X][X], F = F.map (C.comp (evalRingHom i)) + C (X - C i) * A ∧
      ∀ j ∈ A.support, (A.coeff j).natDegree + j < R := by
  obtain ⟨A,hA⟩ := moment_split F i
  refine ⟨A,hA,fun j hj => ?_⟩
  have he := congrArg (fun G : k[X][X] => G.coeff j) (sub_eq_iff_eq_add'.mpr hA)
  simp only [coeff_sub,coeff_map,RingHom.comp_apply,coeff_C_mul] at he
  have hne : (X - C i) * A.coeff j ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero i) (mem_support_iff.mp hj)
  have hF : F.coeff j ≠ 0 := by
    intro hz
    apply hne
    rw [← he,hz]
    simp
  have hle := natDegree_sub_le (F.coeff j) (C ((evalRingHom i) (F.coeff j)))
  rw [he,natDegree_mul (X_sub_C_ne_zero i) (mem_support_iff.mp hj),natDegree_C,
    max_eq_left (Nat.zero_le _)] at hle
  exact (Nat.add_le_add_right ((Nat.le_add_left _ _).trans hle) j).trans_lt
    (hd j (mem_support_iff.mpr hF))

variable {E : Type} [Field E]

theorem moment_map_ne_zero (F : k[X][X]) (i : k) (atPoint : k[X][X] →+* E)
    (hf : Prime F) (hpt : atPoint F = 0) (hi : atPoint (C (X - C i)) ≠ 0) :
    F.map (C.comp (evalRingHom i)) ≠ 0 := by
  intro hz
  obtain ⟨A,hA⟩ := moment_split F i
  rw [hz,zero_add] at hA
  rcases hf.irreducible.isUnit_or_isUnit hA with hu | hu
  · exact not_isUnit_X_sub_C i (isUnit_C.mp hu)
  · rw [hA,map_mul] at hpt
    exact mul_ne_zero hi (hu.map atPoint).ne_zero hpt

theorem moment_specialize_ne_zero (F : k[X][X]) (i : k) (atPoint : k[X][X] →+* E)
    (hf : Prime F) (hpt : atPoint F = 0) (hi : atPoint (C (X - C i)) ≠ 0) :
    F.map (evalRingHom i) ≠ 0 := by
  intro hz
  apply moment_map_ne_zero F i atPoint hf hpt hi
  rw [← Polynomial.map_map,hz,Polynomial.map_zero]

/-- The coefficients of the specialization give a nonzero input to the
    moment matrix, padded to the common number of columns. -/
theorem moment_split_fin (F : k[X][X]) (i : k) (R : ℕ)
    (hd : ∀ j ∈ F.support, (F.coeff j).natDegree + j < R)
    (D : ℕ) (hD : F.natDegree ≤ D) (atPoint : k[X][X] →+* E)
    (hf : Prime F) (hpt : atPoint F = 0) (hi : atPoint (C (X - C i)) ≠ 0) :
    ∃ (A : k[X][X]) (lam : Fin (D+1) → k), lam ≠ 0 ∧
      (∀ j ∈ A.support, (A.coeff j).natDegree + j < R) ∧
      F = (∑ j, C (C (lam j)) * X ^ j.val) + C (X - C i) * A := by
  obtain ⟨A,hA,dA⟩ := moment_split_bound F i R hd
  let lam : Fin (D+1) → k := fun j => evalRingHom i (F.coeff j.val)
  have hs : F.map (C.comp (evalRingHom i)) = ∑ j, C (C (lam j)) * X ^ j.val := by
    have h := (F.map (C.comp (evalRingHom i))).as_sum_range_C_mul_X_pow'
      (Nat.lt_succ_of_le (natDegree_map_le.trans hD))
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa only [coeff_map,RingHom.comp_apply,lam] using h
  refine ⟨A,lam,?_,dA,by rwa [← hs]⟩
  intro hz
  apply moment_map_ne_zero F i atPoint hf hpt hi
  simp [hs,hz]

#print axioms moment_split_bound
#print axioms moment_specialize_ne_zero
#print axioms moment_split_fin
end Buchi.S11
