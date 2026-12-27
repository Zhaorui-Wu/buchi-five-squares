import Mathlib

namespace Buchi.Witt
open MvPolynomial WittVector
variable {R S : Type} [CommRing R] [CommRing S] (p : ℕ) [hp : Fact p.Prime]

def scaleSlots (r : R) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p (fun j => r^(p^j) * x.coeff j)

theorem scale_map (f : R →+* S) (r : R) (x : WittVector p R) :
    WittVector.map f (scaleSlots p r x) =
    scaleSlots p (f r) (WittVector.map f x) := by
  ext n
  simp [scaleSlots, map_coeff]

theorem scale_rat (r : MvPolynomial R ℚ) (x : WittVector p (MvPolynomial R ℚ)) :
    scaleSlots p r x = teichmuller p r * x := by
  apply (ghostMap.bijective_of_invertible p (MvPolynomial R ℚ)).1
  funext n
  simp only [ghostMap_apply, map_mul, ghostComponent_teichmuller]
  rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
      Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [scaleSlots, coeff_mk, mul_pow, ← pow_mul, ← pow_add,
    Nat.add_sub_of_le hi']
  ring

theorem scale_int (r : MvPolynomial R ℤ) (x : WittVector p (MvPolynomial R ℤ)) :
    scaleSlots p r x = teichmuller p r * x := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [scale_map, map_mul, map_teichmuller, scale_rat]

/-- True over all rings, including fields in characteristic p
where ghost components by themselves are insufficient. -/
theorem scale_eq (r : R) (x : WittVector p R) :
    scaleSlots p r x = teichmuller p r * x := by
  obtain ⟨u,rfl⟩ := counit_surjective R r
  obtain ⟨v,rfl⟩ := WittVector.map_surjective _ (counit_surjective R) x
  rw [← scale_map, scale_int, map_mul, map_teichmuller]

theorem scale_add (r : R) (x y : WittVector p R) :
    scaleSlots p r x + scaleSlots p r y = scaleSlots p r (x+y) := by
  simp only [scale_eq, mul_add]

theorem scale_mul (r s : R) (x y : WittVector p R) :
    scaleSlots p r x * scaleSlots p s y = scaleSlots p (r*s) (x*y) := by
  simp only [scale_eq, map_mul]
  ring

#print axioms scale_add
#print axioms scale_mul
end Buchi.Witt
