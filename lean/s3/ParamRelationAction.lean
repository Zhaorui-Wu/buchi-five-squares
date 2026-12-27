import ParamRelationMatrix

open Module MvPolynomial Buchi.S4
namespace Buchi.S3.Param
noncomputable section

variable {n d : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : ℤ} {a x : F}

private theorem scaledInt_relation (q : Fin n → Polynomial ℤ) (hn : 0 < n)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0) :
    ((A:F)*x)^n + ∑ i : Fin n, Polynomial.aeval a (scaledInt A q i) *
      ((A:F)*x)^i.val = 0 := by
  have hm := congrArg (fun t => (A:F)^(n-1) * t) hy
  simp only [mul_add,Finset.mul_sum,mul_zero] at hm
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn] at hm
  rw [mul_pow]
  convert hm using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [scaledInt,map_mul,Polynomial.aeval_C,map_pow,eq_intCast,mul_pow,
    mul_mul_mul_comm,← pow_add,show n-i.val-1+i.val = n-1 by omega]

/-- In the power basis of A*x the homogenized relation matrix represents
    multiplication by A^d R(x,a). No division by A occurs. -/
theorem relationMatrix_action (q : Fin n → Polynomial ℤ) (hn : 0 < n)
    (w : Basis (Fin n) K F) (hw : ∀ i, w i = ((A:F)*x)^i.val)
    (φ : Polynomial ℤ →+* K) (hφ : ∀ p, algebraMap K F (φ p) = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (R : MvPolynomial (Fin 2) ℤ) (hd : R.totalDegree ≤ d) :
    φ.mapMatrix (relationMatrix A q d R) =
      Algebra.leftMulMatrix w ((A:F)^d * MvPolynomial.aeval ![x,a] R) := by
  have hM := planeAction (scaledInt A q) φ ((A:F)*x) w hw (by
    simp_rw [hφ]
    exact scaledInt_relation q hn hy)
  have hterm (p : Polynomial ℤ) (i : ℕ) :
      φ.mapMatrix (p • (planeCompanion (scaledInt A q))^i) =
        Algebra.leftMulMatrix w (Polynomial.aeval a p * ((A:F)*x)^i) := by
    rw [← hφ,← Algebra.smul_def,map_smul (Algebra.leftMulMatrix w),
      map_pow (Algebra.leftMulMatrix w),← hM,← map_pow φ.mapMatrix]
    ext j k
    simp
  rw [relationMatrix,map_sum]
  conv_rhs => rw [R.as_sum,aeval_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have h : e 0 ≤ d :=
    (le_degreeOf_of_mem_support 0 he).trans ((degreeOf_le_totalDegree R 0).trans hd)
  rw [hterm]
  congr 1
  rw [map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
  simp only [eq_intCast,Int.cast_mul,Int.cast_pow,aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow]
  calc
    _ = ((A:F)^(d-e 0) * (A:F)^(e 0)) * ((R.coeff e:F) * (x^(e 0) * a^(e 1))) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel h]

#print axioms relationMatrix_action
end
end Buchi.S3.Param
