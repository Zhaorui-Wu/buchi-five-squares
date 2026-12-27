import SpecializeTracePower

/-! A nonsingular trace Gram matrix gives separability after a change of
coefficients and a nonzero rescaling of the dependent variable.  We work
in the quotient ring, not a field: no irreducibility is needed. -/
open Matrix Module Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
variable {R K A : Type} [CommRing R] [Field K] [CommRing A] [Algebra K A] {n : ℕ}

private theorem companionTrace (p : Fin n → R) (φ : R →+* K) (y : A)
    (v : Basis (Fin n) K A) (hv : ∀ i, v i = y^i.val)
    (h : y^n + ∑ i : Fin n, algebraMap K A (φ (p i)) * y^i.val = 0) :
    φ.mapMatrix (planeGram p) = Algebra.traceMatrix K v := by
  have ha : φ.mapMatrix (planeCompanion p) = Algebra.leftMulMatrix v y := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul,hv,← pow_succ',RingHom.mapMatrix_apply,
      Matrix.map_apply,planeCompanion,Matrix.of_apply]
    split_ifs with hlast hnext
    · rw [hlast,eq_neg_of_add_eq_zero_left h,map_neg,map_neg,map_sum,Finsupp.neg_apply,
        Finsupp.finsetSum_apply]
      simp_rw [← hv,← Algebra.smul_def,map_smul]
      simp [Basis.repr_self,Finsupp.single_apply]
    · rw [← hnext,← hv]
      simp
    · let t : Fin n := ⟨j.val+1,lt_of_le_of_ne j.isLt hlast⟩
      have ht : i ≠ t := fun e => hnext (congrArg Fin.val e)
      rw [show y^(j.val+1) = v t from (hv t).symm]
      simp [Basis.repr_self,ht]
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,planeGram,Matrix.of_apply,
    Algebra.traceMatrix_apply, Algebra.traceForm_apply,hv,hv,← pow_add,
    Algebra.trace_eq_matrix_trace v, map_pow,← ha,← map_pow]
  simp [Matrix.trace]

private theorem trace_reduced (v : Basis (Fin n) K A)
    (h : (Algebra.traceMatrix K v).det ≠ 0) {z : A} (hz : IsNilpotent z) : z = 0 := by
  rw [Algebra.traceMatrix_of_basis] at h
  have hnd := LinearMap.BilinForm.nondegenerate_of_det_ne_zero (Algebra.traceForm K A) v h
  apply hnd.1 z
  intro x
  rw [Algebra.traceForm_apply]
  have hx : IsNilpotent (z*x) := by
    obtain ⟨k,hk⟩ := hz
    exact ⟨k, by rw [mul_pow,hk,zero_mul]⟩
  exact (Algebra.isNilpotent_trace_of_isNilpotent hx).eq_zero

private theorem scaledBasis (f : K[X]) (hf : f.Monic) (hd : f.natDegree = n)
    (u : K) (hu : u ≠ 0) :
    ∃ v : Basis (Fin n) K (AdjoinRoot f),
      ∀ i, v i = (algebraMap K (AdjoinRoot f) (u⁻¹) * AdjoinRoot.root f)^i.val := by
  let e : Fin (AdjoinRoot.powerBasis' hf).dim ≃ Fin n := finCongr hd
  let v := (AdjoinRoot.powerBasis' hf).basis.reindex e
  refine ⟨v.unitsSMul (fun i => Units.mk0 (u⁻¹^i.val) (pow_ne_zero _ (inv_ne_zero hu))), ?_⟩
  intro i
  rw [Basis.unitsSMul_apply]
  change (u⁻¹^i.val) • v i = _
  rw [Algebra.smul_def,map_pow,mul_pow,Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

private theorem inverseScale (p : Fin n → R) (φ : R →+* K) (r : K) (hr : r ≠ 0) (x : A)
    (hx : x^n + ∑ i : Fin n, algebraMap K A (φ (p i) * r^(n-i.val)) * x^i.val = 0) :
    let y := algebraMap K A (r⁻¹) * x
    y^n + ∑ i : Fin n, algebraMap K A (φ (p i)) * y^i.val = 0 := by
  have h := congrArg (fun z => algebraMap K A (r⁻¹^n) * z) hx
  simp only [mul_add,Finset.mul_sum,mul_zero] at h
  change _ + _ = 0
  apply Eq.trans _ h
  rw [mul_pow, map_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,← mul_assoc,← mul_assoc,← map_pow,← map_pow,← map_mul,← map_mul]
  congr 2
  rw [← mul_assoc,mul_comm _ (φ _),mul_assoc]
  congr 1
  have he : r⁻¹^n = r⁻¹^(n-i.val) * r⁻¹^i.val := by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
  rw [he, mul_right_comm,
    inv_pow r (n-i.val), inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul]

theorem separable_scaled [CharZero K] (p : Fin n → R) (φ : R →+* K)
    (hφ : Function.Injective φ) (hδ : (planeGram p).det ≠ 0) (r : K) (hr : r ≠ 0) :
    (X^n + ∑ i : Fin n, C (φ (p i) * r^(n-i.val)) * X^i.val).Separable := by
  let a := fun i : Fin n => φ (p i) * r^(n-i.val)
  let f := X^n + ∑ i : Fin n, C (a i) * X^i.val
  have hf : f.Monic := monic_X_pow_add (degree_sum_fin_lt a)
  have hd : f.natDegree = n := natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt ((degree_sum_fin_lt a).trans_eq
      (degree_X_pow n).symm)).trans (degree_X_pow n))
  obtain ⟨v,hv⟩ := scaledBasis f hf hd r hr
  have hx : aeval (AdjoinRoot.root f) f = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  simp only [f,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C] at hx
  have ht := companionTrace p φ _ v hv (inverseScale p φ r hr _ hx)
  have hg : (Algebra.traceMatrix K v).det ≠ 0 := by
    rw [← ht, ← RingHom.map_det]
    exact (map_ne_zero_iff φ hφ).mpr hδ
  change f.Separable
  rw [PerfectField.separable_iff_squarefree,← isRadical_iff_squarefree_of_ne_zero hf.ne_zero]
  intro k g h
  apply AdjoinRoot.mk_eq_zero.mp
  apply trace_reduced v hg
  exact ⟨k, by rw [← map_pow,AdjoinRoot.mk_eq_zero]; exact h⟩

#print axioms separable_scaled
end
end Buchi.S4.Window.NF.RR.JD
