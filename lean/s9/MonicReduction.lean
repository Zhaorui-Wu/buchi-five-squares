import PowerPigeon
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

namespace Buchi.S9

variable {R : Type*} [CommRing R] {I J : Ideal R} {x : R} {n : ℕ}

/-- In the binomial expansion leave only the pure top power outside J. -/
private theorem one_pure_power (hI : I = J ⊔ Ideal.span {x}) (d : ℕ) :
    I ^ (d + 1) ≤ J * I ^ d ⊔ Ideal.span {x} ^ (d + 1) := by
  have hx : Ideal.span {x} ≤ I := hI ▸ le_sup_right
  induction d with
  | zero => simpa using hI.le
  | succ d ih =>
      calc
        I ^ (d + 1 + 1) = (J ⊔ Ideal.span {x}) * I ^ (d + 1) := by
          rw [pow_succ' I (d+1), ← hI]
        _ ≤ J * I ^ (d + 1) ⊔ (J * I ^ d ⊔ Ideal.span {x} ^ (d+1)) * Ideal.span {x} := by
          rw [Ideal.sup_mul, mul_comm (Ideal.span {x})]
          exact sup_le_sup le_rfl (Ideal.mul_mono_left ih)
        _ ≤ _ := by
          rw [Ideal.sup_mul, mul_assoc, pow_succ I d, pow_succ (Ideal.span {x}) (d+1)]
          exact sup_le le_sup_left (sup_le
            ((Ideal.mul_mono_right (Ideal.mul_mono_right hx)).trans le_sup_left) le_sup_right)

/-- A monic relation of degree n+1 removes one generator at a cost of n. -/
theorem reduction_of_monic (hI : I = J ⊔ Ideal.span {x})
    (hmon : x ^ (n+1) ∈ J * I ^ n) (j : ℕ) :
    I ^ (n + j) ≤ J ^ j := by
  have h : I ^ (n+1) ≤ J * I ^ n := by
    refine (one_pure_power hI n).trans (sup_le le_rfl ?_)
    rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
  have hh : I ^ (n + j) ≤ J ^ j * I ^ n := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [← Nat.add_assoc, pow_succ I, pow_succ J, mul_assoc (J ^ j)]
        refine (Ideal.mul_mono_left ih).trans ?_
        rw [mul_assoc, ← pow_succ]
        exact Ideal.mul_mono_right h
  exact hh.trans Ideal.mul_le_left

open MvPolynomial

variable {K : Type*} [Field K] [Algebra K R] {σ : Type*}

/-- In degree d the evaluation error has one factor from J and d−1 from I. -/
theorem homogeneous_congruence {u : σ → R} {v : σ → K} (hx : x ∈ I)
    (hu : ∀ i, u i ∈ I) (hv : ∀ i, u i - algebraMap K R (v i) * x ∈ J)
    {F : MvPolynomial σ K} (hF : F.IsHomogeneous n) :
    aeval u F - algebraMap K R (eval v F) * x ^ n ∈ J * I ^ (n - 1) := by
  have step {P : MvPolynomial σ K} {d : ℕ}
      (hP : aeval u P - algebraMap K R (eval v P) * x ^ d ∈ J * I ^ (d - 1))
      (i : σ) :
      aeval u (X i * P) - algebraMap K R (eval v (X i * P)) * x ^ (d + 1) ∈
        J * I ^ (d + 1 - 1) := by
    have h1 := Ideal.mul_mem_mul hP (hu i)
    rw [mul_assoc, ← pow_succ] at h1
    have h2 := Ideal.mul_mem_mul (hv i) (Ideal.pow_mem_pow hx d)
    have h3 := (J * I ^ d).add_mem
      (Ideal.mul_mono_right (Ideal.pow_le_pow_right (show d ≤ d - 1 + 1 by omega)) h1)
      ((J * I ^ d).mul_mem_left (algebraMap K R (eval v P)) h2)
    simp only [map_mul, aeval_X, eval_X, Nat.add_sub_cancel, pow_succ]
    convert h3 using 1
    ring
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hp hq =>
      rw [map_add, map_add, map_add, add_mul, add_sub_add_comm]
      exact (J * I ^ (n-1)).add_mem hp hq
  | monomial d r hr =>
      rw [← hr, Pi.one_def, ← Finsupp.degree_eq_weight_one]
      clear hr
      induction d using Finsupp.induction with
      | zero => simp [← C_apply]
      | single_add i b d _ hb0 ih =>
          clear hb0
          rw [map_add, Finsupp.degree_single, monomial_single_add]
          induction b with
          | zero => simpa using ih
          | succ b hb =>
              rw [pow_succ', mul_assoc, Nat.succ_add]
              exact step hb i

variable [Infinite K] {T : Finset R}

/-- A homogeneous relation over an infinite field removes one generator.
    No change-of-variables automorphism is needed: project onto a direction
    where F is nonzero and take the errors as the new generators. -/
theorem reduce_once {F : MvPolynomial T K}
    (hF : F.IsHomogeneous (n+1)) (hne : F ≠ 0)
    (hrel : aeval (fun i : T => (i : R)) F = 0) :
    ∃ U : Finset R, U.card < T.card ∧
      (∀ y ∈ U, y ∈ Ideal.span (T : Set R)) ∧
      ∀ j : ℕ, (Ideal.span (T : Set R)) ^ (n+j) ≤ (Ideal.span (U : Set R)) ^ j := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : T → K, eval v F ≠ 0 :=
    not_forall.mp (fun h => hne (hF.eq_zero_of_forall_eval_eq_zero h))
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hv
    rw [show v = 0 from _root_.funext h, eval_zero, constantCoeff_eq]
    exact hF.coeff_eq_zero (by simp)
  let x := algebraMap K R (v i)⁻¹ * (i : R)
  let w := fun j : T => (j : R) - algebraMap K R (v j) * x
  let U := (Finset.univ.erase i).image w
  let I := Ideal.span (T : Set R)
  let J := Ideal.span (U : Set R)
  have hiT (j : T) : (j : R) ∈ I := Ideal.subset_span j.2
  have hx : x ∈ I := I.mul_mem_left _ (hiT i)
  have hU (y : R) (hy : y ∈ U) : y ∈ I := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact I.sub_mem (hiT j) (I.mul_mem_left _ hx)
  have hw (j : T) : w j ∈ J := by
    by_cases hij : j = i
    · subst j
      simp [w, x, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hi]
    exact Ideal.subset_span (Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, rfl⟩)
  refine ⟨U, ?_, hU, ?_⟩
  · refine lt_of_le_of_lt Finset.card_image_le ?_
    simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ i)
  have hI : I = J ⊔ Ideal.span {x} := by
    refine le_antisymm (Ideal.span_le.mpr ?_)
      (sup_le (Ideal.span_le.mpr (fun y hy => hU y hy))
        ((Ideal.span_singleton_le_iff_mem I).mpr hx))
    intro y hy
    have hj := hw ⟨y, hy⟩
    change y - algebraMap K R (v ⟨y, hy⟩) * x ∈ J at hj
    exact Submodule.mem_sup.mpr ⟨_, hj, _, Ideal.mem_span_singleton.mpr
      (dvd_mul_left x _), sub_add_cancel _ _⟩
  have h := homogeneous_congruence (v := v) hx hiT hw hF
  rw [hrel, zero_sub, neg_mem_iff, Nat.add_sub_cancel] at h
  have h' := (J * I ^ n).mul_mem_left (algebraMap K R (eval v F)⁻¹) h
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul] at h'
  exact reduction_of_monic hI h'

/-- Compose the shifts rather than keeping track of norms of module generators. -/
theorem reduction_of_relations (s : ℕ)
    (h : ∀ V : Finset R, s < V.card → ∃ d : ℕ, ∃ F : MvPolynomial V K,
      F.IsHomogeneous (d+1) ∧ F ≠ 0 ∧ aeval (fun i : V => (i : R)) F = 0)
    (V : Finset R) :
    ∃ (T : Finset R) (b : ℕ), (∀ y ∈ T, y ∈ Ideal.span (V : Set R)) ∧ T.card ≤ s ∧
      ∀ j : ℕ, (Ideal.span (V : Set R)) ^ (b+j) ≤ (Ideal.span (T : Set R)) ^ j := by
  induction e : V.card using Nat.strong_induction_on generalizing V with
  | h k ih =>
      by_cases hvs : s < V.card
      · obtain ⟨d, F, hd, hF, hrel⟩ := h V hvs
        obtain ⟨U, hu, hmem, hstep⟩ := reduce_once hd hF hrel
        obtain ⟨T, b, hT, hcard, hred⟩ := ih U.card (hu.trans_eq e) U rfl
        have hle : Ideal.span (U : Set R) ≤ Ideal.span (V : Set R) :=
          Ideal.span_le.mpr (fun y hy => hmem y hy)
        refine ⟨T, d+b, fun y hy => hle (hT y hy), hcard, fun j => ?_⟩
        rw [Nat.add_assoc]
        exact (hstep (b+j)).trans (hred j)
      exact ⟨V, 0, fun _ hy => Ideal.subset_span hy, not_lt.mp hvs, fun j => by simp⟩

#print axioms reduction_of_relations

end Buchi.S9
