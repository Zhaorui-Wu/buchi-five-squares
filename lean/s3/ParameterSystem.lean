import ParameterConjBase

/-! Integral linear equations on matrix entries. There is one trace
equation and one equation per product-table row and relation. -/

open Matrix
open scoped Kronecker
namespace Buchi.S3
noncomputable section

variable {k n m ι : Type*} [Field k] [Fintype n] [DecidableEq n]

/-- Unflatten a vector of entries with row index first. -/
def parameterDecode (n k : Type*) [Field k] :
    (n × n → k) ≃ₗ[k] Matrix n n k where
  toFun x := Matrix.of fun i j => x (i,j)
  invFun A p := A p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coefficient of A_(i,j) in one row of M (A⊗1 + 1⊗A) v. -/
def parameterRow {R : Type*} [CommRing R] (M : Matrix m (n × n) R) (v : n × n → R)
    (r : m) (p : n × n) : R :=
  (∑ u, M r (p.1,u) * v (p.2,u)) + ∑ u, M r (u,p.1) * v (u,p.2)

/-- Integer system indexed by trace (none) or a relation and a row. -/
def parameterSystem (M : Matrix m (n × n) ℤ) (V : ι → n × n → ℤ) :
    Matrix (Option (ι × m)) (n × n) ℤ :=
  Matrix.of fun r p => match r with
    | none => if p.1 = p.2 then 1 else 0
    | some (i,j) => parameterRow M (V i) j p

theorem lieDeriv_mulVec (A : Matrix n n k) (v : n × n → k) (i u : n) :
    (lieDeriv A *ᵥ v) (i,u) = (∑ j, A i j * v (j,u)) + ∑ j, A u j * v (i,j) := by
  rw [lieDeriv,add_mulVec,Pi.add_apply]
  simp [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

omit [DecidableEq n] in
private theorem parameter_swap (M v A : n → n → k) :
    (∑ i, ∑ j, (∑ u, M i u * v j u) * A i j) =
      ∑ i, ∑ u, M i u * ∑ j, A i j * v j u := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => by ring

theorem parameterRow_mul (M : Matrix m (n × n) k) (v : n × n → k) (r : m) (x : n × n → k) :
    parameterRow M v r ⬝ᵥ x = (M *ᵥ (lieDeriv (parameterDecode n k x) *ᵥ v)) r := by
  conv_lhs => rw [dotProduct,Fintype.sum_prod_type]
  conv_rhs => rw [mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [lieDeriv_mulVec,parameterRow,add_mul,mul_add,Finset.sum_add_distrib]
  congr 1
  · exact parameter_swap (fun i u => M r (i,u)) (fun j u => v (j,u))
      (fun i j => x (i,j))
  · conv_rhs => rw [Finset.sum_comm]
    exact parameter_swap (fun i u => M r (u,i)) (fun j u => v (u,j))
      (fun i j => x (i,j))

variable (M : Matrix m (n × n) ℤ) (V : ι → n × n → ℤ)
local notation "ℚM" => Matrix.map M (Int.castRingHom ℚ)
local notation "ℚS" => Matrix.map (parameterSystem M V) (Int.castRingHom ℚ)

theorem parameterSystem_none (x : n × n → ℚ) :
    (ℚS *ᵥ x) none = (parameterDecode n ℚ x).trace := by
  change (ℚS *ᵥ x) none = ∑ i, x (i,i)
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,parameterSystem]

theorem parameterSystem_some (x : n × n → ℚ) (j : ι) (r : m) :
    (ℚS *ᵥ x) (some (j,r)) =
      (ℚM *ᵥ (lieDeriv (parameterDecode n ℚ x) *ᵥ fun p => (V j p : ℚ))) r := by
  rw [← parameterRow_mul]
  simp [Matrix.mulVec,dotProduct,parameterSystem,parameterRow]

/-- Testing the given spanning family of relations is sufficient. -/
theorem parameterSystem_kernel
    (hspan : Submodule.span ℚ (Set.range fun i p => (V i p : ℚ)) =
      LinearMap.ker (ℚM).mulVecLin) :
    LinearMap.ker (ℚS).mulVecLin =
      (parameterConjSpace (ℚM)).comap (parameterDecode n ℚ).toLinearMap := by
  ext x
  change ℚS *ᵥ x = 0 ↔ parameterDecode n ℚ x ∈ parameterConjSpace (ℚM)
  rw [mem_parameterConjSpace]
  constructor
  · intro hx
    refine ⟨(parameterSystem_none M V x).symm.trans (congrFun hx none),?_⟩
    have hle : LinearMap.ker (ℚM).mulVecLin ≤
        LinearMap.ker ((ℚM) * lieDeriv (parameterDecode n ℚ x)).mulVecLin := by
      rw [← hspan,Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      change ((ℚM) * lieDeriv (parameterDecode n ℚ x)) *ᵥ (fun p => (V j p : ℚ)) = 0
      rw [← mulVec_mulVec]
      exact funext fun r => (parameterSystem_some M V x j r).symm.trans (congrFun hx (some (j,r)))
    intro y hy
    rw [mulVec_mulVec]
    exact hle (show y ∈ LinearMap.ker (ℚM).mulVecLin from hy)
  · rintro ⟨ht,h⟩
    funext row
    rcases row with _|⟨j,r⟩
    · exact (parameterSystem_none M V x).trans ht
    · have hj : (fun p => (V j p : ℚ)) ∈ LinearMap.ker (ℚM).mulVecLin :=
        hspan ▸ Submodule.subset_span (Set.mem_range_self j)
      exact (parameterSystem_some M V x j r).trans (congrFun (h _ hj) r)

theorem parameterSystem_finrank
    (hspan : Submodule.span ℚ (Set.range fun i p => (V i p : ℚ)) =
      LinearMap.ker (ℚM).mulVecLin)
    (hd : Module.finrank ℚ (parameterConjSpace (ℚM)) = 3) :
    Module.finrank ℚ (LinearMap.ker (ℚS).mulVecLin) = 3 := by
  rw [parameterSystem_kernel M V hspan,
    ((parameterDecode n ℚ).ofSubmodule' (parameterConjSpace (ℚM))).finrank_eq,hd]

theorem parameterSystem_span
    (hspan : Submodule.span ℚ (Set.range fun i p => (V i p : ℚ)) =
      LinearMap.ker (ℚM).mulVecLin)
    {J : Type*} (G : J → n × n → ℤ)
    (hG : Submodule.span ℚ (Set.range fun i p => (G i p : ℚ)) =
      LinearMap.ker (ℚS).mulVecLin) :
    Submodule.span ℚ (Set.range fun i =>
        (Matrix.of fun r s => G i (r,s)).map (Int.castRingHom ℚ)) =
      parameterConjSpace (ℚM) := by
  have hh := congrArg (Submodule.map (parameterDecode n ℚ).toLinearMap) hG
  rw [parameterSystem_kernel M V hspan,
    Submodule.map_comap_eq_of_surjective (f := (parameterDecode n ℚ).toLinearMap)
    (parameterDecode n ℚ).surjective,Submodule.map_span,← Set.range_comp] at hh
  exact hh

#print axioms parameterSystem_finrank
#print axioms parameterSystem_span
end
end Buchi.S3
