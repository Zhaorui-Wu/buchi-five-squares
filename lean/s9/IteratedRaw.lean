import IteratedCharge

open Polynomial
namespace Buchi.S9.Iterated
noncomputable section

variable {m : ℕ} (p : ℕ) [Fact p.Prime]

/-- The two summands have identical raw scaling in every Witt slot. -/
private theorem raw_vector (l b : Bool) :
    WittVector.map (slotScale C (fun j : Both m => rawWt p j.2)) (vector p ℤ m l b) =
      Buchi.Witt.scaleSlots p X (WittVector.map C (vector p ℤ m l b)) := by
  apply WittVector.ext
  intro j
  by_cases hj : j ≤ m <;>
    simp [slotScale,vector,Buchi.Witt.scaleSlots,hj,rawWt]

private theorem raw_compose (g : MvPolynomial (Increments m) ℤ) :
    slotScale C (fun j : Both m => rawWt p j.2) (compose p ℤ m g) =
      (slotScale C (rawWt p) g).map (compose p ℤ m) := by
  let ψ : Dbl ℤ m →+* (Dbl ℤ m)[X] := slotScale C (fun j : Both m => rawWt p j.2)
  suffices ψ.comp (compose p ℤ m) =
      (mapRingHom (compose p ℤ m)).comp (slotScale C (rawWt p)) from DFunLike.congr_fun this g
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    simp [ψ,slotScale,compose]
  · intro i
    have hh : WittVector.map ψ (vector p ℤ m false i.1 + vector p ℤ m true i.1) =
        Buchi.Witt.scaleSlots p X
          (WittVector.map C (vector p ℤ m false i.1 + vector p ℤ m true i.1)) := by
      rw [map_add, raw_vector, raw_vector, Buchi.Witt.scale_add, ← map_add]
    simp only [RingHom.comp_apply, coe_mapRingHom, compose, slotScale,
      MvPolynomial.eval₂Hom_X', Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    exact congrArg (fun v => v.coeff i.2.val) hh

/-- Every surviving monomial of an iterated Witt translation has
exactly the original raw weight. -/
theorem raw_match (a : Increments m →₀ ℕ) (b : Both m →₀ ℕ)
    (h : (compose p ℤ m (MvPolynomial.monomial a 1)).coeff b ≠ 0) :
    Finsupp.weight (rawWt p) a = Finsupp.weight (fun j : Both m => rawWt p j.2) b := by
  have he := slotScale_coeff C (fun j : Both m => rawWt p j.2)
    (compose p ℤ m (MvPolynomial.monomial a 1)) b (Finsupp.weight (rawWt p) a)
  rw [raw_compose,slotScale_monomial,map_one,Polynomial.map_one,one_mul,
    Polynomial.map_mul,Polynomial.map_pow,map_X,map_C] at he
  by_contra hne
  rw [mul_comm,coeff_C_mul_X_pow,ite_eq_left rfl,mul_comm,coeff_C_mul_X_pow,
    ite_eq_right hne] at he
  exact h he

#print axioms raw_match
end
end Buchi.S9.Iterated
