import ParameterConj

open Matrix
open scoped Kronecker
namespace Buchi.S3
noncomputable section

variable {k n m V : Type*} [Field k] [Fintype n] [CommRing V] [Algebra k V]

/-- Evaluate a matrix-vector product as a linear combination of the
values of its columns. -/
private theorem lie_linear_sum [Fintype m] (g : m → V) (D : Matrix m n k) (x : n → k) :
    ∑ i, (D *ᵥ x) i • g i = ∑ j, x j • ∑ i, D i j • g i := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

variable {a : ℕ}

private theorem lie_basis_column (f : Fin (a+1) → V) (g : Fin (2*a+1) → V)
    (hfg : ∀ i j, f i * f j = g ⟨i.val+j.val,by omega⟩) (p : Fin (a+1) × Fin (a+1)) :
    (∑ m, lieTable k a m p • g m) = f p.1 * f p.2 := by
  let u : Fin (2*a+1) := ⟨p.1.val+p.2.val,by omega⟩
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [lieTable,Matrix.of_apply,ite_eq_left rfl,one_smul,hfg]
  · intro v _ hv
    rw [lieTable,Matrix.of_apply,ite_eq_right (fun he => hv (Fin.ext he)),zero_smul]

omit [Fintype n] in
private theorem lie_basis_product (P : Matrix (Fin (a+1)) n k) (w : n → V)
    (f : Fin (a+1) → V) (hw : ∀ i, w i = ∑ j, P j i • f j) (q : n × n) :
    (∑ p, (P ⊗ₖ P) p q • (f p.1 * f p.2)) = w q.1 * w q.2 := by
  rcases q with ⟨i,j⟩
  simp only [hw,Fintype.sum_prod_type,Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- Product relations read directly in a common algebra, for instance
f i = t^i / D and g j = t^j / D². -/
theorem conjTable_of_basis (M : Matrix m (n × n) k) (P : Matrix (Fin (a+1)) n k)
    (w : n → V) (f : Fin (a+1) → V) (g : Fin (2*a+1) → V)
    (hw : ∀ i, w i = ∑ j, P j i • f j)
    (hfg : ∀ i j, f i * f j = g ⟨i.val+j.val,by omega⟩)
    (hg : LinearIndependent k g)
    (hm : ∀ x : n × n → k, M *ᵥ x = 0 ↔ ∑ q, x q • (w q.1 * w q.2) = 0) :
    ConjTable M P := by
  intro x
  have he : (∑ i, (lieTable k a *ᵥ ((P ⊗ₖ P) *ᵥ x)) i • g i) =
      ∑ q, x q • (w q.1 * w q.2) := by
    rw [lie_linear_sum]
    simp_rw [lie_basis_column (k := k) f g hfg]
    rw [lie_linear_sum (fun p => f p.1 * f p.2) (P ⊗ₖ P) x]
    simp_rw [lie_basis_product P w f hw]
  rw [hm,← he]
  constructor
  · intro h
    exact funext (Fintype.linearIndependent_iff.mp hg _ h)
  · intro h
    rw [h]
    simp

variable {F : Type*} [Field F] [Algebra k F]

open Polynomial in
theorem parameterConj_powers (d : ℕ) {t D : F} (ht : Transcendental k t) (hD : D ≠ 0) :
    LinearIndependent k (fun i : Fin (d+1) => t ^ i.val / D) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro x hx i
  let p : Polynomial k := ∑ j : Fin (d+1), monomial j.val (x j)
  have hp : aeval t p = 0 := by
    unfold p
    rw [map_sum]
    simp only [Algebra.smul_def,← mul_div_assoc,← Finset.sum_div,div_eq_zero_iff,hD,
      or_false] at hx
    simp only [aeval_monomial]
    exact hx
  have he := (transcendental_iff.mp ht) p hp
  have hc := congrArg (fun Q : Polynomial k => Q.coeff i.val) he
  change p.coeff i.val = (0 : Polynomial k).coeff i.val at hc
  unfold p at hc
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Polynomial.coeff_monomial_same,Polynomial.coeff_zero] at hc
  · exact hc
  · intro j _ hji
    exact Polynomial.coeff_monomial_of_ne _ (fun e => hji (Fin.ext e.symm))

theorem conjTable_of_parameter (M : Matrix m (n × n) k) (P : Matrix (Fin (a+1)) n k)
    (w : n → F) {t D : F} (ht : Transcendental k t) (hD : D ≠ 0)
    (hw : ∀ i, w i = ∑ j, P j i • (t^j.val / D))
    (hm : ∀ x : n × n → k, M *ᵥ x = 0 ↔ ∑ q, x q • (w q.1 * w q.2) = 0) :
    ConjTable M P := by
  refine conjTable_of_basis M P w _ _ hw ?_ (parameterConj_powers (2*a) ht (pow_ne_zero 2 hD)) hm
  intro i j
  simp only [div_mul_div_comm,pow_add,sq]

#print axioms conjTable_of_basis
#print axioms conjTable_of_parameter
end
end Buchi.S3
