import Mathlib

/-! Adjoin one square root while retaining a specified integral specialization. -/
namespace Buchi.S2
open QuadraticAlgebra
noncomputable section

variable {R : Type} [CommRing R]

private def squareSpecialize (r : R) (ε : R →+* ℤ) (b : ℤ) (h : ε r = b^2) :
    QuadraticAlgebra R r 0 →+* ℤ where
  toFun z := ε z.re + ε z.im * b
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by simp [h]; ring

/-- Select a domain component below the kernel of evaluation at b.
A nonzero scalar is regular in the quadratic algebra, so no such scalar
can be lost in the quotient by a minimal prime. -/
theorem project_lift_square [IsDomain R] (r : R) (ε : R →+* ℤ) (b : ℤ)
    (h : ε r = b^2) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S)
      (ι : R →+* S) (δ : S →+* ℤ) (w : S),
      Function.Injective ι ∧ δ.comp ι = ε ∧ δ w = b ∧ w^2 = ι r ∧
        ∀ s : S, ∃ x y : R, s = ι x + ι y*w := by
  let A := QuadraticAlgebra R r 0
  let f : A →+* ℤ := squareSpecialize r ε b h
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨P,hP,hle⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker f) bot_le
  have : P.IsPrime := hP.isPrime
  let q : A →+* A ⧸ P := Ideal.Quotient.mk P
  let ι := q.comp (algebraMap R A)
  let δ := Ideal.Quotient.lift P f (fun _ hx => hle hx)
  refine ⟨A ⧸ P, inferInstance, inferInstance, ι, δ, q ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_contra hn
    have hm : algebraMap R A (x-y) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_sub, sub_eq_zero]
      exact hxy
    apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hm hP
    exact algebraMap_mem_nonZeroDivisors_iff.mpr (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hn))
  · ext x
    change ε (algebraMap R A x).re + ε (algebraMap R A x).im * b = ε x
    simp [A]
  · change ε 0 + ε 1 * b = b
    simp
  · rw [← map_pow, sq, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
    rfl
  · intro s
    obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) s
    refine ⟨z.re,z.im,?_⟩
    change q z = q (algebraMap R A z.re) + q (algebraMap R A z.im) * q ω
    rw [← map_mul, ← map_add]
    apply congrArg q
    rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one]
    exact (re_smul_add_im_smul z).symm

#print axioms project_lift_square
end
end Buchi.S2
