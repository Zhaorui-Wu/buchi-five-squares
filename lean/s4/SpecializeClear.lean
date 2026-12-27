import SpecializeIntegral
open Polynomial Matrix Module
noncomputable section
namespace Buchi.S4

variable {A K F : Type} [CommRing A] [Field K] [Algebra A K] {n : ℕ}

theorem scaledCharacteristic (M : Matrix (Fin n) (Fin n) K) (d : K) (j : Fin n) :
    (d • M).charpoly.coeff j.val = d^(n-j.val) * M.charpoly.coeff j.val := by
  have h (N : Matrix (Fin n) (Fin n) K) :=
    N.charpoly_coeff_eq_sum_minors (n-j.val) (by simp)
  simp only [Fintype.card_fin,Nat.sub_sub_self j.isLt.le] at h
  rw [h,h,mul_left_comm (d^_)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  change (d • M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det = _
  rw [Matrix.det_smul,Fintype.card_coe,(Finset.mem_powersetCard.mp hs).2]

variable [IsIntegrallyClosed A] [IsFractionRing A K]
  [Field F] [Algebra A F] [Algebra K F] [IsScalarTower A K F]

/-- In a basis over Frac(A), let M be a matrix over A for multiplication
by Δ f, with f integral over A. Dividing the j-th characteristic coefficient
by Δ^(n-j) is exact IN A. The resulting monic polynomial annihilates f.
In particular this gives specialization-safe division for A = E[ξ]. -/
theorem clearDiscriminant (b : Basis (Fin n) K F) (Δ : A) (f : F)
    (hf : IsIntegral A f) (M : Matrix (Fin n) (Fin n) A)
    (hM : M.map (algebraMap A K) = Algebra.leftMulMatrix b (algebraMap A F Δ * f)) :
    ∃ p : Fin n → A, (∀ j, M.charpoly.coeff j.val = Δ^(n-j.val) * p j) ∧
      f^n + ∑ j : Fin n, algebraMap A F (p j) * f^j.val = 0 := by
  let N := Algebra.leftMulMatrix b f
  have hN : IsIntegral A N := hf.map ((Algebra.leftMulMatrix b).restrictScalars A)
  choose p hp using fun j : Fin n =>
    IsIntegrallyClosed.algebraMap_eq_of_integral (integralCharacteristic N hN j.val)
  refine ⟨p,?_,?_⟩
  · intro j
    have hm : M.map (algebraMap A K) = algebraMap A K Δ • N := by
      rw [hM,IsScalarTower.algebraMap_apply A K F,← Algebra.smul_def,map_smul]
    apply IsFractionRing.injective A K
    rw [map_mul,map_pow,hp,← coeff_map,← Matrix.charpoly_map,hm,scaledCharacteristic]
  · have he := Algebra.aeval_charpoly_leftMulMatrix b f
    have hm := N.charpoly_monic.as_sum
    rw [N.charpoly_natDegree_eq_dim,Fintype.card_fin,← Fin.sum_univ_eq_sum_range] at hm
    change aeval f N.charpoly = 0 at he
    rw [hm] at he
    simp only [map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C] at he
    simp only [IsScalarTower.algebraMap_apply A K F,hp]
    exact he

#print axioms clearDiscriminant
end Buchi.S4
