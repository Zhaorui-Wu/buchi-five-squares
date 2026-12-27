import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A singular box matrix produces a common zero. The normal-form
recurrences suffice; no quotient-basis or confluence assumption is needed. -/
open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

private def moment (q : (ι → ℕ) → K) : MvPolynomial ι K →ₗ[K] K :=
  (Finsupp.linearCombination K (fun e : ι →₀ ℕ => q e)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

omit [Fintype ι] in
private theorem moment_monomial (q : (ι → ℕ) → K) (e : ι →₀ ℕ) (r : K) :
    moment q (monomial e r) = r * q e := by
  exact Finsupp.linearCombination_single K (v := fun d : ι →₀ ℕ => q d) r e

/-- The polynomials annihilating every translate of q form an ideal. -/
private def momentIdeal (q : (ι → ℕ) → K) : Ideal (MvPolynomial ι K) where
  carrier := {p | ∀ g, moment q (g * p) = 0}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro p r hp hr g
    rw [mul_add, map_add, hp g, hr g, add_zero]
  smul_mem' := by
    intro c p hp g
    rw [smul_eq_mul, ← mul_assoc]
    exact hp _

private theorem momentIdeal_ne_top {q : (ι → ℕ) → K} (hn : q ≠ 0) :
    momentIdeal q ≠ ⊤ := by
  intro ht
  have h : (1 : MvPolynomial ι K) ∈ momentIdeal q := ht.symm ▸ Submodule.mem_top
  apply hn
  funext e
  change q e = 0
  have he := h (monomial (Finsupp.equivFunOnFinite.symm e) 1)
  simpa only [mul_one, moment_monomial, one_mul, Finsupp.coe_equivFunOnFinite_symm] using he

private def terms (T : Finset (ι → ℕ)) (F : (ι → ℕ) → K) : MvPolynomial ι K :=
  ∑ b ∈ T, monomial (Finsupp.equivFunOnFinite.symm b) (F b)

private theorem eval_terms (T : Finset (ι → ℕ)) (F : (ι → ℕ) → K) (z : ι → K) :
    aeval z (terms T F) = ∑ b ∈ T, F b * ∏ j, z j ^ b j := by
  rw [terms, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private theorem moment_terms (q : (ι → ℕ) → K) (T : Finset (ι → ℕ))
    (F : (ι → ℕ) → K) (d : ι →₀ ℕ) (r : K) :
    moment q (monomial d r * terms T F) = r * ∑ b ∈ T, F b * q (d + b) := by
  rw [terms, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [monomial_mul_monomial, moment_monomial, mul_assoc]
  rfl

omit [Fintype ι] in
private theorem mem_momentIdeal {q : (ι → ℕ) → K} {p : MvPolynomial ι K}
    (h : ∀ d r, moment q (monomial d r * p) = 0) : p ∈ momentIdeal q := by
  intro g
  induction g using MvPolynomial.induction_on' with
  | monomial d r => exact h d r
  | add f g hf hg => rw [add_mul, map_add, hf, hg, add_zero]

variable [DecidableEq ι]
  {a v : ι → ℕ} {T : ι → Finset (ι → ℕ)} {F : ι → (ι → ℕ) → K}
  {T₀ : Finset (ι → ℕ)} {F₀ : (ι → ℕ) → K}

/-- A nonzero sequence killed by all translates of the box relations
and of the test polynomial forces a common zero by the Nullstellensatz. -/
private theorem common_of_moments [IsAlgClosed K] {q : (ι → ℕ) → K} (hn : q ≠ 0)
    (hr : ∀ i e, q (e + Pi.single i (a i)) = ∑ b ∈ T i, F i b * q (e+b))
    (ht : ∀ e, (∑ b ∈ T₀, F₀ b * q (e+b)) = 0) :
    ∃ z : ι → K, (∀ i, z i ^ a i = ∑ b ∈ T i, F i b * ∏ j, z j ^ b j) ∧
      (∑ b ∈ T₀, F₀ b * ∏ j, z j ^ b j) = 0 := by
  obtain ⟨I,hI,hsub⟩ := Ideal.exists_le_maximal (momentIdeal q) (momentIdeal_ne_top hn)
  obtain ⟨z,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hI
  have hz (p : MvPolynomial ι K) (hp : p ∈ momentIdeal q) : aeval z p = 0 :=
    (mem_vanishingIdeal_singleton_iff z p).mp (hsub hp)
  refine ⟨z, fun i => ?_, ?_⟩
  · rw [← eval_terms, ← aeval_X (R := K) z i, ← map_pow, ← sub_eq_zero, ← map_sub]
    apply hz
    apply mem_momentIdeal
    intro d r
    rw [mul_sub, map_sub, moment_terms, X_pow_eq_monomial, monomial_mul_monomial,
      moment_monomial, mul_one, Finsupp.coe_add, Finsupp.single_eq_pi_single, hr, sub_self]
  · rw [← eval_terms]
    apply hz
    apply mem_momentIdeal
    intro d r
    rw [moment_terms, ht, mul_zero]

/-- Any sequence satisfying the box recurrences is determined by its
values on the box. Here only uniqueness for zero data is needed. -/
private theorem zero_of_box {q : (ι → ℕ) → K}
    (hwt : ∀ i, ∀ b ∈ T i, (∑ j, v j * b j) < v i * a i)
    (hr : ∀ i e, q (e + Pi.single i (a i)) = ∑ b ∈ T i, F i b * q (e+b))
    (hb : ∀ x : ∀ i, Fin (a i), q (fun j => (x j).val) = 0) :
    ∀ e, q e = 0 := by
  intro e
  induction e using (measure fun d : ι → ℕ => ∑ j, v j * d j).wf.induction with
  | h e ih =>
    by_cases he : ∀ i, e i < a i
    · exact hb (fun i => ⟨e i, he i⟩)
    push Not at he
    obtain ⟨i,hi⟩ := he
    have hs : Pi.single i (a i) ≤ e := by
      intro j
      by_cases h : j = i
      · subst j; simpa using hi
      · simp [Pi.single_eq_of_ne h]
    let d := e - Pi.single i (a i)
    have hd : d + Pi.single i (a i) = e := funext fun j => Nat.sub_add_cancel (hs j)
    rw [← hd, hr]
    refine Finset.sum_eq_zero fun b hb' => ?_
    have hlt : (∑ j, v j * (d+b) j) < ∑ j, v j * e j := by
      conv_rhs => rw [← hd]
      simp only [Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
      refine Nat.add_lt_add_left ?_ _
      rw [Finset.sum_eq_single i (f := fun j => v j * (Pi.single i (a i) : ι → ℕ) j)]
      · simpa using hwt i b hb'
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    rw [ih _ hlt, mul_zero]

omit [Fintype ι] in
/-- Translating a solution of the box relations by another polynomial
preserves all the recurrences. -/
private theorem test_recurrence {q : (ι → ℕ) → K}
    (hr : ∀ i e, q (e + Pi.single i (a i)) = ∑ b ∈ T i, F i b * q (e+b))
    (T₀ : Finset (ι → ℕ)) (F₀ : (ι → ℕ) → K) (i : ι) (e : ι → ℕ) :
    (∑ b ∈ T₀, F₀ b * q (e + Pi.single i (a i) + b)) =
      ∑ c ∈ T i, F i c * (∑ b ∈ T₀, F₀ b * q (e+c+b)) := by
  simp_rw [add_right_comm e (Pi.single i (a i)), hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_right_comm e b c, mul_left_comm]

/-- For either elimination: if the polynomials have no common zero then
the multiplication matrix of the test polynomial is nonsingular. -/
theorem box_det_ne_zero [IsAlgClosed K]
    (N : (ι → ℕ) → (∀ i, Fin (a i)) → K)
    (M : Matrix (∀ i, Fin (a i)) (∀ i, Fin (a i)) K)
    (hwt : ∀ i, ∀ b ∈ T i, (∑ j, v j * b j) < v i * a i)
    (hb : ∀ x y : ∀ i, Fin (a i), N (fun j => (x j).val) y = if x = y then 1 else 0)
    (hr : ∀ i e y, N (e + Pi.single i (a i)) y = ∑ b ∈ T i, F i b * N (e+b) y)
    (hm : ∀ y x, M y x = ∑ b ∈ T₀, F₀ b * N ((fun j => (x j).val) + b) y)
    (hno : ¬ ∃ z : ι → K, (∀ i, z i ^ a i = ∑ b ∈ T i, F i b * ∏ j, z j ^ b j) ∧
      (∑ b ∈ T₀, F₀ b * ∏ j, z j ^ b j) = 0) : M.det ≠ 0 := by
  intro hs
  obtain ⟨u,hu,hzero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hs
  let q := fun e => ∑ y, u y * N e y
  have hn : q ≠ 0 := by
    intro h
    apply hu
    funext x
    have h' := congrFun h (fun j => (x j).val)
    simpa [q, hb] using h'
  have hq (i : ι) (e : ι → ℕ) :
      q (e + Pi.single i (a i)) = ∑ b ∈ T i, F i b * q (e+b) := by
    simp only [q, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  apply hno
  apply common_of_moments hn hq
  apply zero_of_box hwt (test_recurrence hq T₀ F₀)
  intro x
  have hx := congrFun hzero x
  simp only [Matrix.vecMul, dotProduct, hm, Finset.mul_sum, Pi.zero_apply] at hx
  simp only [q, Finset.mul_sum]
  rw [Finset.sum_comm] at hx
  refine Eq.trans (Finset.sum_congr rfl ?_) hx
  exact fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

#print axioms box_det_ne_zero

end
end Buchi.S9
