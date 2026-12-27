import ParamPrimitiveCassels

/-! Convert the small-zero theorem to the matrix trace form. -/

open scoped nonZeroDivisors
open Matrix
namespace Buchi.S3.Param

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem traceCombination {R : Type*} [CommRing R] (M : Fin 3 → Matrix n n R) (x : Fin 3 → R) :
    Matrix.trace ((∑ i, x i • M i)^2) =
      ∑ i, ∑ j, Matrix.trace (M i * M j) * x i * x j := by
  rw [sq, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem clearWeights {x : Fin 3 → ℚ} (hx : x ≠ 0) :
    ∃ (z : Fin 3 → ℤ) (d : ℚ), z ≠ 0 ∧ ∀ i, (z i : ℚ) = d * x i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ x
  have hd : (b.val:ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.property
  have h (i : Fin 3) : ∃ c : ℤ, (c:ℚ) = (b.val:ℚ) * x i := by
    obtain ⟨c,hc⟩ := hb i
    exact ⟨c, by simpa only [eq_intCast, zsmul_eq_mul] using hc⟩
  choose z hz using h
  refine ⟨z,b.val,?_,hz⟩
  rintro rfl
  apply hx
  funext i
  exact (mul_eq_zero.mp (by simpa using (hz i).symm : (b.val:ℚ) * x i = 0)).resolve_left hd

omit [DecidableEq n] in
theorem tracePairBound {M : Fin 3 → Matrix n n ℤ} {H : ℤ}
    (hn : 0 ≤ H) (hM : ∀ i r s, |M i r s| ≤ H) (i j : Fin 3) :
    |Matrix.trace (M i * M j)| ≤ (Fintype.card n:ℤ)^2 * H^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc
    _ ≤ ∑ _r : n, ∑ _s : n, H * H := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
      rw [abs_mul]
      exact mul_le_mul (hM i r s) (hM j s r) (abs_nonneg _) hn
    _ = _ := by simp; ring

theorem traceTripleSmall {M : Fin 3 → Matrix n n ℤ} {H : ℤ}
    (hn : 0 ≤ H) (hM : ∀ i r s, |M i r s| ≤ H)
    (hex : ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      Matrix.trace ((∑ i, x i • (M i).map (Int.castRingHom ℚ))^2) = 0) :
    let D := (6*((Fintype.card n:ℤ)^2 * H^2 + 1))^3
    ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ Matrix.trace ((∑ i, y i • M i)^2) = 0 ∧
      (∀ i, |y i| ≤ D) ∧ ∀ r s, |(∑ i, y i • M i) r s| ≤ 3*D*H := by
  intro D
  obtain ⟨x,hx,h⟩ := hex
  rw [traceCombination] at h
  obtain ⟨z,d,hz,hd⟩ := clearWeights hx
  let A (i j : Fin 3) := Matrix.trace (M i * M j)
  have hc (i j) : (A i j:ℚ) =
      Matrix.trace ((M i).map (Int.castRingHom ℚ) * (M j).map (Int.castRingHom ℚ)) := by
    simp [A, Matrix.trace, Matrix.mul_apply]
  have he : (∑ i, ∑ j, A i j * z i * z j) = 0 := by
    apply (Int.cast_injective (α := ℚ))
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, hd, hc]
    rw [← mul_zero (d^2), ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨y,hy,he',hb⟩ := ternary_small (A := A) (tracePairBound hn hM) ⟨z,hz,he⟩
  refine ⟨y,hy,(traceCombination M y).trans he',hb,?_⟩
  intro r s
  have hd' : 0 ≤ D := by unfold D; positivity
  rw [Matrix.sum_apply]
  calc
    _ ≤ ∑ _i : Fin 3, D*H := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
      exact mul_le_mul (hb i) (hM i r s) (abs_nonneg _) hd'
    _ = _ := by simp; ring

#print axioms traceTripleSmall
end Buchi.S3.Param
