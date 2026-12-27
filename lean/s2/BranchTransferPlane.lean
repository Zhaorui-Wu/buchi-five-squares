import BranchGeometryList

open MvPolynomial
namespace Buchi.S2

/-- A projected plane relation pulls back to one rational relation in
the five original coordinates, so it holds at every realization of the ideal. -/
theorem projected_generic {E D : Type} [Field E] [CharZero E] [Field D] [CharZero D]
    {a : Fin 5 → E} {b : Fin 5 → D} {F : MvPolynomial (Fin 2) ℤ} {i : Fin 5} {t : ℕ}
    (he : ∀ Q : MvPolynomial (Fin 5) ℚ, aeval a Q = 0 ↔ aeval b Q = 0)
    (hf : aeval ![a i,ProjectChoice.Z t a] F = 0) :
    aeval ![b i,ProjectChoice.Z t b] F = 0 := by
  let φ : Fin 2 → MvPolynomial (Fin 5) ℚ := ![X i,ProjectChoice.Z t X]
  have ev {K : Type} [Field K] [CharZero K] (c : Fin 5 → K) :
      aeval c (aeval φ F) = aeval ![c i,ProjectChoice.Z t c] F := by
    let ψ : MvPolynomial (Fin 5) ℚ →+* K := (aeval c).toRingHom
    change ψ (aeval φ F) = _
    rw [map_aeval,aeval_eq_eval₂Hom,
      show ψ.comp (algebraMap ℤ (MvPolynomial (Fin 5) ℚ)) = algebraMap ℤ K by ext; simp,
      show (fun j => ψ (φ j)) = ![c i,ProjectChoice.Z t c] by
        funext j
        fin_cases j <;> simp [ψ,φ,ProjectChoice.Z]]
  rw [← ev b,← he,ev a]
  exact hf

#print axioms projected_generic
end Buchi.S2
