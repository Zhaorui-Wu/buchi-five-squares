import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Mathlib

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory

namespace Buchi.S11
noncomputable section

/-- Arithmetic evaluation commutes with the universal Witt coordinates
through order n. There is no assertion about the higher coordinates. -/
private theorem truncated_eval (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {ι : Type} (n : ℕ) (z : ι → ℤ) (q : MvPolynomial ι ℤ) (hq : eval z q = 0) :
    let E := ev K (fun _ : ι => n) (wittVector_2 p K z)
    ∀ j < n, E ((aeval (aevalIdentity p (fun _ : ι => n) K) q).coeff j) = 0 := by
  intro E
  let t := WittVector.truncate (p := p) (R := K) n
  let V := aevalIdentity p (fun _ : ι => n) K
  let ψ := WittVector.map (p := p) E.toRingHom
  let f : MvPolynomial ι ℤ →+* TruncatedWittVector p n K :=
    t.comp (ψ.comp (aeval V).toRingHom)
  have he : f = (Int.castRingHom _).comp (eval z) := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    intro i
    change t (ψ (aeval V (X i : MvPolynomial ι ℤ))) = _
    rw [aeval_X, RingHom.comp_apply, eval_X]
    refine Eq.trans ?_ (map_intCast t (z i))
    apply wittVectorIffCoeff.mpr
    intro j hj
    change (WittVector.map E.toRingHom (aevalIdentity p (fun _ : ι => n) K i)).coeff j = _
    rw [WittVector.map_coeff, aevalIdentityIdentity hj]
    change E (X _) = _
    exact aeval_X _ _
  have hz : WittVector.truncate n (ψ (aeval V q)) = WittVector.truncate n 0 := by
    change f q = _
    rw [he, RingHom.comp_apply, hq, map_zero, map_zero]
  intro j hj
  have h := wittVectorIffCoeff.mp hz j hj
  rw [WittVector.zero_coeff] at h
  exact h

/-- Discrepancy slots vanish at the integer labels. The lower support
cutoff then kills the entire mapped discrepancy space, including n = 0. -/
theorem discrepancy_vanish (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {ι κ : Type} (n k : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ i, eval z (ρ i) = 0) :
    let r := fun i => aeval (aevalIdentity p (fun _ : ι => n) K) (ρ i)
    let A := (submoduleDep_3 p (fun _ : κ => n) K 1 1 ⊓
      submoduleDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
    ∀ x ∈ A, ev K (fun _ : ι => n) (wittVector_2 p K z) x = 0 := by
  intro r A x hx
  let E := ev K (fun _ : ι => n) (wittVector_2 p K z)
  have he : E.comp (ev K (fun _ : κ => n) r) =
      aeval (0 : elimInr (fun _ : κ => n) → K) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, ev, aeval_X, aeval_X]
    exact truncated_eval p K n z (ρ v.1.1) (hρ _) v.1.2 v.2
  obtain ⟨q, ⟨hq,_⟩, rfl⟩ := hx
  have hz : q.coeff 0 = 0 := by
    by_contra hn
    change q ∈ submoduleDep_3 p (fun _ : κ => n) K 1 1 at hq
    rw [submoduleDep_3, mem_restrictSupport_iff] at hq
    have h : (1:ℝ) ≤ asIdealEqP p (1 : κ → ℝ) (0 : ProjectiveVarietiesCondition (fun _ : κ => n)) :=
      hq (mem_support_iff.mpr hn)
    simp only [asIdealEqP, map_zero] at h
    exact (not_le.mpr zero_lt_one) h
  change E.comp (ev K (fun _ : κ => n) r) q = 0
  rw [he, aeval_zero, constantCoeff_eq, hz, map_zero]

end
end Buchi.S11
