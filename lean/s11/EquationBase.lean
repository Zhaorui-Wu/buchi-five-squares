import Labelled

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Buchi.S11
noncomputable section

theorem grpOver_X (p : ℕ) (K : Type) [Field K] {ι : Type} (i : ι) :
    grpOver p (fun _ : ι => 22) K (MvPolynomial.map (Int.castRingHom K) (X i)) =
      (X (⟨(i,0), show 0 < 22 by decide⟩ : elimInr (fun _ : ι => 22)) :
        idealMvPowerSeries K (fun _ : ι => 22)) ^ (p^21) := by
  rw [MvPolynomial.map_X, grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk, dite_eq_left (by decide)]

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι κ : Type}

/-- On integral equations the powered base substitution is exactly the
21-fold Frobenius of the constant Witt coordinate. -/
theorem equation_base_eq (ρ : κ → MvPolynomial ι ℤ) (i : κ) :
    grpOver p (fun _ : ι => 22) K (MvPolynomial.map (Int.castRingHom K) (ρ i)) =
      (labelledEquations p K ρ i).coeff 0 ^ (p^21) := by
  let dep := fun _ : ι => 22
  let R := idealMvPowerSeries K dep
  let f : MvPolynomial ι ℤ →+* R :=
    (grpOver p dep K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))
  let g : MvPolynomial ι ℤ →+* R :=
    (iterateFrobenius R p 21).comp (WittVector.constantCoeff.comp
      (aeval (aevalIdentity p dep K)).toRingHom)
  have h : f = g := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro j
    change grpOver p dep K (MvPolynomial.map (Int.castRingHom K) (X j)) =
      (aeval (aevalIdentity p dep K) (X j : MvPolynomial ι ℤ)).coeff 0 ^ (p^21)
    rw [MvPolynomial.map_X, grpOver, aeval_X, aeval_X]
    rfl
  exact DFunLike.congr_fun h (ρ i)

/-- The base coordinate raised to p^21 has normalized weight exactly one. -/
private theorem base_weight (i : κ) :
    asIdealEqP p (dep := fun _ : κ => 22) (1 : κ → ℝ)
      (Finsupp.single (⟨(i,0), show 0 < 22 by decide⟩ : elimInr (fun _ : κ => 22)) (p^21)) = 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  erw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  change (p:ℝ)^21 * ((p:ℝ)^(0+1:ℕ) / (p:ℝ)^22) = 1
  rw [← mul_div_assoc, ← pow_add, div_self (by positivity)]

theorem equation_base (ρ : κ → MvPolynomial ι ℤ) (i : κ) :
    grpOver p (fun _ : ι => 22) K (MvPolynomial.map (Int.castRingHom K) (ρ i)) ∈
      PrimeRecursion.submoduleInProof_15 p K 22 primeK (labelledEquations p K ρ) := by
  let v : elimInr (fun _ : κ => 22) := ⟨(i,0), show 0 < 22 by decide⟩
  let q : idealMvPowerSeries K (fun _ : κ => 22) := X v ^ (p^21)
  have hk : (1:ℝ) ≤ primeK := by
    have h : 1 ≤ primeK :=
      Nat.mul_pos (show 0 < BuchiS8.R^100 by decide +kernel) invC_pos
    exact_mod_cast h
  have hlo : q ∈ submoduleDep_3 p (fun _ : κ => 22) K 1 1 := by
    rw [submoduleDep_3, show q = X v ^ (p^21) from rfl, X_pow_eq_monomial,
      monomial_mem_restrictSupport]
    exact Or.inl (base_weight p i).ge
  have hhi : q ∈ submoduleDep p (fun _ : κ => 22) K 1 primeK := by
    rw [submoduleDep, show q = X v ^ (p^21) from rfl, X_pow_eq_monomial,
      monomial_mem_restrictSupport]
    exact Or.inl ((base_weight p i).le.trans hk)
  refine ⟨q, ⟨hlo,hhi⟩, ?_⟩
  change ev K (fun _ : κ => 22) (labelledEquations p K ρ) (X v ^ (p^21)) = _
  rw [equation_base_eq, map_pow, ev, aeval_X]

end
end Buchi.S11
