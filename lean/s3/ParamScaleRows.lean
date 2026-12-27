import ParamScaleMinor

/-! One coefficient matrix, with rows indexed by exponents actually
appearing in the cleared polynomials. No bound on the number of rows
enters the determinant cost. -/

open Polynomial Matrix Buchi.S4
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

structure Fractions where
  p : ℤ[X]
  q : ℤ[X]
  r : ℤ[X]
  s : ℤ[X]

variable {n : ℕ}

def column (A : Fractions) (m : SampleIndex n) : ℤ[X] :=
  A.p^(m.val 0) * A.q^(n - m.val 0) * (A.r^(m.val 1) * A.s^(n - m.val 1))

def rows (A : Fractions) (n : ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun m : SampleIndex n => (column A m).support

def mat (A : Fractions) (n : ℕ) : Matrix (rows A n) (SampleIndex n) KA :=
  Matrix.of fun i m => ((column A m).coeff i.val : KA)

def combine (A : Fractions) (c : SampleIndex n → KA) : KA[X] :=
  ∑ m, C (c m) * (column A m).map (algebraMap ℤ KA)

theorem combineZero (A : Fractions) (c : SampleIndex n → KA) :
    (mat A n).mulVec c = 0 ↔ combine A c = 0 := by
  have he (i : ℕ) : (combine A c).coeff i =
      ∑ m, (((column A m).coeff i:ℤ):KA) * c m := by
    simp only [combine, finsetSum_coeff, coeff_C_mul, coeff_map, eq_intCast]
    simp only [mul_comm]
  constructor
  · intro h
    ext i
    rw [he, coeff_zero]
    by_cases hi : i ∈ rows A n
    · exact congrFun h ⟨i,hi⟩
    · apply Finset.sum_eq_zero
      intro m hm
      have ht : i ∉ (column A m).support := fun ht =>
        hi (Finset.mem_biUnion.mpr ⟨m,hm,ht⟩)
      rw [notMem_support_iff.mp ht, Int.cast_zero, zero_mul]
  · intro h
    funext i
    exact (he i.val).symm.trans (by rw [h, coeff_zero]; rfl)

def weight (x y : ℚ) (m : SampleIndex n) : KA :=
  (algebraMap ℚ KA x)^(m.val 0) * (algebraMap ℚ KA y)^(m.val 1)

def rescale (x y : ℚ) (c : SampleIndex n → KA) : SampleIndex n → KA :=
  fun i => c i / weight x y i

theorem weight_ne {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (m : SampleIndex n) :
    weight x y m ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))
    (pow_ne_zero _ ((_root_.map_ne_zero _).mpr hy))

variable {E : Type} [Field E] [Algebra KA E] {x y : ℚ} {t : E} {v : Fin 2 → E}

omit [Algebra KA E] in
private theorem term {u a b z : E} {i : ℕ} (hi : i ≤ n) (he : u*b = z*a) :
    z^i * (a^i * b^(n-i)) = b^n * u^i := by
  rw [← mul_assoc, ← mul_pow, ← he, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi,
    mul_comm]

def common (A : Fractions) (t : E) (n : ℕ) : E :=
  (aeval t A.q)^n * (aeval t A.s)^n

theorem column_eval (A : Fractions)
    (hp : v 0 * aeval t A.q = algebraMap KA E (algebraMap ℚ KA x) * aeval t A.p)
    (hr : v 1 * aeval t A.s = algebraMap KA E (algebraMap ℚ KA y) * aeval t A.r)
    (m : SampleIndex n) :
    algebraMap KA E (weight x y m) * aeval t (column A m) =
      common A t n * (v 0 ^ m.val 0 * v 1 ^ m.val 1) := by
  have h (i : Fin 2) : m.val i ≤ n := Nat.le_of_lt_succ ((indexEmbedding n m) i).isLt
  simp only [weight, column, common, map_mul, map_pow]
  rw [mul_mul_mul_comm, term (h 0) hp, term (h 1) hr, mul_mul_mul_comm]

theorem combined_eval (A : Fractions) (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : v 0 * aeval t A.q = algebraMap KA E (algebraMap ℚ KA x) * aeval t A.p)
    (hr : v 1 * aeval t A.s = algebraMap KA E (algebraMap ℚ KA y) * aeval t A.r)
    (c : SampleIndex n → KA) :
    aeval t (combine A c) =
      common A t n * MvPolynomial.aeval v (samplePolynomial (rescale x y c)) := by
  rw [combine, map_sum, samplePolynomial, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hm : aeval t ((column A m).map (algebraMap ℤ KA)) = aeval t (column A m) := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ KA E, ← aeval_def]
  rw [map_mul, aeval_C, hm, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    mul_left_comm (common A t n), ← column_eval A hp hr m, ← mul_assoc]
  simp only [rescale, ← map_mul, div_mul_cancel₀ _ (weight_ne hx hy _)]

#print axioms combined_eval
end Buchi.S3.Param
