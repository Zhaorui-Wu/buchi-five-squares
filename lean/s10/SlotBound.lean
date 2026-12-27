import ContactNumbers
import JetTrunc
import WittScale

open Polynomial WittVector Buchi.Witt
namespace Buchi.S10
noncomputable section

variable {ι k : Type} [Field k]

/-- Record the degree budget in the exponent of a new variable. Only its
coefficients through order `D` matter; later terms never enter a lower product. -/
private def filtered (k : Type) [Field k] (b : ι → ℕ) (A D : ℕ) :
    Subring (Polynomial (MvPolynomial ι k)) where
  carrier := {q | ∀ n ≤ D, q.coeff n ∈ globalB k b (A * n)}
  zero_mem' := by
    intro n _
    rw [coeff_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy n hn
    rw [coeff_add]
    exact Submodule.add_mem _ (hx n hn) (hy n hn)
  neg_mem' := by
    intro x hx n hn
    rw [coeff_neg]
    exact Submodule.neg_mem _ (hx n hn)
  one_mem' := by
    intro n _
    rw [coeff_one]
    split
    · rw [global_mem_iff]
      simp
    · exact Submodule.zero_mem _
  mul_mem' := by
    intro x y hx hy n hn
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro ij hij
    have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← he, Nat.mul_add]
    exact global_mul b _ _ _ _ (hx ij.1 (by omega)) (hy ij.2 (by omega))

private theorem scaled_mem (p : ℕ) [hp : Fact p.Prime] (b : ι → ℕ)
    (v : WittVector p (MvPolynomial ι k)) (j u : ℕ)
    (hv : ∀ i ≤ j, v.coeff i ∈ globalB k b (u * p^i)) (i : ℕ) :
    (scaleSlots p X (WittVector.map C v)).coeff i ∈ filtered k b u (p^j) := by
  intro n hn
  rw [scaleSlots, coeff_mk, map_coeff, coeff_mul_C, coeff_X_pow]
  split
  · next e =>
      have he : n = p^i := by omega
      subst n
      rw [one_mul]
      exact hv i ((pow_le_pow_iff_right₀ hp.out.one_lt).mp hn)
  · rw [zero_mul]
    exact Submodule.zero_mem _

private theorem subring_add (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (S : Subring R)
    (v w : WittVector p R) (hv : ∀ i, v.coeff i ∈ S) (hw : ∀ i, w.coeff i ∈ S) (j : ℕ) :
    (v+w).coeff j ∈ S := by
  let V : WittVector p S := WittVector.mk p fun i => ⟨v.coeff i, hv i⟩
  let W : WittVector p S := WittVector.mk p fun i => ⟨w.coeff i, hw i⟩
  have hV : WittVector.map S.subtype V = v := WittVector.ext fun _ => rfl
  have hW : WittVector.map S.subtype W = w := WittVector.ext fun _ => rfl
  rw [← hV, ← hW, ← map_add, map_coeff]
  exact ((V+W).coeff j).property

theorem shift_slot_bound_const (p : ℕ) [Fact p.Prime] {ι k : Type} [Field k] (b : ι → ℕ)
    (v w : WittVector p (MvPolynomial ι k)) (j : Fin 22) (u : ℕ)
    (hv : ∀ i ≤ j.val, v.coeff i ∈ globalB k b (u * p^i))
    (hw : ∀ i ≤ j.val, w.coeff i ∈ globalB k b (u * p^i)) :
    (v+w).coeff j.val ∈ globalB k b (u * p^j.val) := by
  have ha := subring_add p _ _ _ (scaled_mem p b v _ u hv) (scaled_mem p b w _ u hw) j.val
  rw [scale_add, ← map_add, scaleSlots, coeff_mk, map_coeff] at ha
  have hb := ha (p^j.val) le_rfl
  rwa [coeff_mul_C, coeff_X_pow, ite_eq_left rfl, one_mul] at hb

theorem shift_slot_bound (p : ℕ) [Fact p.Prime] {ι k : Type} [Field k] (b : ι → ℕ)
    (v w : WittVector p (MvPolynomial ι k)) (j : Fin 22)
    (hv : ∀ i ≤ j.val, v.coeff i ∈ globalB k b ((1 + 30*i) * p^i))
    (hw : ∀ i ≤ j.val, w.coeff i ∈ globalB k b ((1 + 30*i) * p^i)) :
    (v+w).coeff j.val ∈ globalB k b (bWt p j) := by
  have mono (i : ℕ) (hi : i ≤ j.val) :
      globalB k b ((1 + 30*i) * p^i) ≤ globalB k b ((1 + 30*j.val) * p^i) := by
    intro f hf
    rw [global_mem_iff] at hf ⊢
    intro z hz
    exact (hf z hz).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _))
  exact shift_slot_bound_const p b v w j (1 + 30*j.val)
    (fun i hi => mono i hi (hv i hi)) (fun i hi => mono i hi (hw i hi))

end
end Buchi.S10
