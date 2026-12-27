import Mathlib
open Polynomial Matrix
noncomputable section
namespace Buchi.S4
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {n : ℕ}

/-- An integral matrix over the fraction field has integral characteristic
coefficients, even if its individual entries need not be integral. -/
theorem integralCharacteristic (M : Matrix (Fin n) (Fin n) K)
    (hM : IsIntegral A M) (j : ℕ) : IsIntegral A (M.charpoly.coeff j) := by
  let S := AlgebraicClosure K
  let φ := IsScalarTower.toAlgHom A K S
  let N := M.map (algebraMap K S)
  have hN : IsIntegral A N := hM.map φ.mapMatrix
  apply (isIntegral_algebraMap_iff (R := A) (A := K) (B := S)).mp
  rw [← coeff_map,← Matrix.charpoly_map]
  apply Polynomial.isIntegral_coeff_of_factors N.charpoly
    (by rw [N.charpoly_monic.leadingCoeff]; exact isIntegral_one)
    (IsAlgClosed.splits _) _
  intro z hz
  obtain ⟨p,hp,he⟩ := hN
  rw [← aeval_def] at he
  have hs := N.mem_spectrum_of_isRoot_charpoly hz
  have ht : (p.map (algebraMap A S)).eval z ∈
      spectrum S (aeval N (p.map (algebraMap A S))) :=
    spectrum.subset_polynomial_aeval _ _ ⟨z,hs,rfl⟩
  rw [aeval_map_algebraMap,he,spectrum.mem_iff,sub_zero] at ht
  refine ⟨p,hp,?_⟩
  rw [← eval_map]
  by_contra h
  exact ht ((isUnit_iff_ne_zero.mpr h).map _)

#print axioms integralCharacteristic
end Buchi.S4
