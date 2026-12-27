import Mathlib

open MvPolynomial
namespace Buchi.S10
noncomputable section

variable {ι : Type}

/-- The global space of polynomials of weighted degree at most d. -/
def globalB (k : Type) [Field k] (b : ι → ℕ) (d : ℕ) : Submodule k (MvPolynomial ι k) :=
  restrictSupport k {u | Finsupp.weight b u ≤ d}

variable {k : Type} [Field k]

theorem global_mem_iff (b : ι → ℕ) (d : ℕ) (x : MvPolynomial ι k) :
    x ∈ globalB k b d ↔ ∀ u ∈ x.support, Finsupp.weight b u ≤ d := by
  rw [globalB, mem_restrictSupport_iff, Set.subset_def]
  rfl

theorem global_mul (b : ι → ℕ) (d e : ℕ) (x y : MvPolynomial ι k)
    (hx : x ∈ globalB k b d) (hy : y ∈ globalB k b e) :
    x * y ∈ globalB k b (d + e) := by
  classical
  rw [global_mem_iff] at hx hy ⊢
  intro u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp (support_mul x y hu)
  rw [map_add]
  exact Nat.add_le_add (hx v hv) (hy w hw)

theorem global_exists (b : ι → ℕ) {Q : Type} [Fintype Q] (E : Q → MvPolynomial ι k) :
    ∃ C, ∀ q, E q ∈ globalB k b C := by
  let deg (q : Q) := (E q).support.sup (Finsupp.weight b)
  refine ⟨Finset.univ.sup deg,fun q => (global_mem_iff _ _ _).mpr ?_⟩
  intro u hu
  exact (Finset.le_sup (f := Finsupp.weight b) hu).trans
    (Finset.le_sup (f := deg) (Finset.mem_univ q))

theorem global_const (b : ι → ℕ) (a : k) :
    C a ∈ globalB k b 0 := by
  rw [C_apply, globalB, monomial_mem_restrictSupport]
  exact Or.inl (by simp)

theorem global_pow (b : ι → ℕ) (d : ℕ) {x : MvPolynomial ι k}
    (hx : x ∈ globalB k b d) (n : ℕ) : x^n ∈ globalB k b (n*d) := by
  induction n with
  | zero => simpa using global_const b (1 : k)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact global_mul b _ _ _ _ ih hx

private theorem global_monomial (b : ι → ℕ) (e : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k)
    (hE : ∀ i, e.symm (X i) ∈ globalB k b (b i)) (u : ι →₀ ℕ) (a : k) :
    e.symm (monomial u a) ∈ globalB k b (Finsupp.weight b u) := by
  induction u using Finsupp.induction with
  | zero =>
    rw [← C_apply, map_zero, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
    exact global_const b a
  | single_add i n u _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single, smul_eq_mul]
    exact global_mul b _ _ _ _ (global_pow b _ (hE i) n) ih

private theorem trunc_weight (b c : ι → ℕ) (D s : ℕ) (hs : 0 < s)
    (hb : ∀ i, s * b i ≤ D * c i) (m : ℕ) (u : ι →₀ ℕ)
    (hu : Finsupp.weight c u < m*s) : Finsupp.weight b u ≤ m*D := by
  apply Nat.le_of_mul_le_mul_left _ hs
  calc
    _ ≤ D * Finsupp.weight c u := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [smul_eq_mul, Nat.mul_left_comm s (u i), Nat.mul_left_comm D (u i)]
      exact Nat.mul_le_mul_left _ (hb i)
    _ ≤ D * (m*s) := Nat.mul_le_mul_left _ hu.le
    _ = _ := by ac_rfl

/-- Keep precisely the local terms of weight below ms, and pull them back.
    The global bound on the inverse coordinate functions costs at most mD. -/
theorem global_trunc (b c : ι → ℕ) (e : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k)
    (hE : ∀ i, e.symm (X i) ∈ globalB k b (b i))
    (D s : ℕ) (hs : 0 < s) (hb : ∀ i, s * b i ≤ D * c i)
    (m : ℕ) (x : MvPolynomial ι k) :
    ∃ y ∈ globalB k b (m*D), ∀ u ∈ (e (x-y)).support, m*s ≤ Finsupp.weight c u := by
  classical
  let T := (e x).support.filter fun u => Finsupp.weight c u < m*s
  refine ⟨e.symm (∑ u ∈ T, monomial u ((e x).coeff u)),?_,?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun u hu => ?_
    have h := trunc_weight b c D s hs hb m u (Finset.mem_filter.mp hu).2
    rw [global_mem_iff]
    intro v hv
    exact ((global_mem_iff _ _ _).mp (global_monomial b e hE u _) v hv).trans h
  · rw [map_sub, AlgEquiv.apply_symm_apply]
    intro u hu
    by_contra! hlo
    apply mem_support_iff.mp hu
    rw [coeff_sub, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    by_cases h : u ∈ (e x).support
    · simp [T,h,hlo]
    · simp [T,h,notMem_support_iff.mp h]

#print axioms global_trunc
#print axioms global_exists

end
end Buchi.S10
