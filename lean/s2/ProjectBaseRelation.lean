import ProjectBaseLift
import ProjectSliceDet

open Polynomial
namespace Buchi.S2
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ

private def baseRelation (A : Plane) : (Polynomial ℤ)[X] :=
  MvPolynomial.aeval ![C X, X] A

variable {R : Type} [CommRing R]

private theorem baseRelation_map (A : Plane) (u : R) :
    (baseRelation A).map (aeval u).toRingHom = MvPolynomial.aeval ![C u, X] A := by
  let ψ : (Polynomial ℤ)[X] →+* R[X] := mapRingHom (aeval u).toRingHom
  change ψ (MvPolynomial.aeval ![C X, X] A) = _
  rw [MvPolynomial.map_aeval,MvPolynomial.aeval_eq_eval₂Hom,
    show ψ.comp (algebraMap ℤ (Polynomial ℤ)[X]) = algebraMap ℤ R[X] by ext; simp,
    show (fun i : Fin 2 => ψ (![C X, X] i)) = ![C u, X] by
      funext i; fin_cases i <;> simp [ψ]]

/-- Specializing the first coordinate at a transcendental element preserves a
nonzero defining equation for the second, with no increase in degree. -/
theorem projectBaseRelation {A : Plane} {u v : R} (hne : A ≠ 0)
    (hu : Transcendental ℤ u) (hz : MvPolynomial.aeval ![u,v] A = 0) :
    ∃ p : R[X], p ≠ 0 ∧ p.natDegree ≤ A.totalDegree ∧ p.eval v = 0 ∧
      ∀ i, ∃ q : Polynomial ℤ, aeval u q = p.coeff i := by
  let w := (MvPolynomial.X 0 : Plane)
  have he : (baseRelation A).map (aeval w).toRingHom = sliceA A := baseRelation_map A w
  have h₁ : baseRelation A ≠ 0 := by
    intro h
    exact sliceA_ne_zero hne (by rw [← he,h,Polynomial.map_zero])
  have h₂ := sliceA_natDegree A
  have hw : Function.Injective (aeval w : Polynomial ℤ →ₐ[ℤ] Plane).toRingHom :=
    transcendental_iff_injective.mp (MvPolynomial.transcendental_X ℤ 0)
  rw [← he, natDegree_map_eq_of_injective hw] at h₂
  refine ⟨(baseRelation A).map (aeval u).toRingHom,?_,natDegree_map_le.trans h₂,?_,?_⟩
  · exact (Polynomial.map_ne_zero_iff (transcendental_iff_injective.mp hu)).mpr h₁
  · rw [baseRelation_map]
    let ψ : R[X] →+* R := evalRingHom v
    change ψ (MvPolynomial.aeval ![C u, X] A) = 0
    rw [MvPolynomial.map_aeval,
      show ψ.comp (algebraMap ℤ R[X]) = algebraMap ℤ R by ext; simp,
      show (fun i : Fin 2 => ψ (![C u, X] i)) = ![u, v] by
        funext i; fin_cases i <;> simp [ψ]]
    exact hz
  · intro i
    exact ⟨(baseRelation A).coeff i, (coeff_map ..).symm⟩

/-- Either orientation of a generic point gives a bounded equation over
the polynomial subring in the transcendental coordinate. -/
def baseEquation (u v : R) (d : ℕ) : Prop :=
  Transcendental ℤ u ∧ ∃ p : R[X], p ≠ 0 ∧ p.natDegree ≤ d ∧ p.eval v = 0 ∧
    ∀ i, ∃ q : Polynomial ℤ, aeval u q = p.coeff i

theorem projectBaseLiftBounded {A : Plane} {x y : ℤ} (hne : A ≠ 0)
    (hz : MvPolynomial.eval ![x,y] A = 0) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (ε : S →+* ℤ) (u v : S),
      ε u = x ∧ ε v = y ∧ MvPolynomial.aeval ![u,v] A = 0 ∧
      (baseEquation u v A.totalDegree ∨ baseEquation v u A.totalDegree) := by
  obtain ⟨S,r,d,ε,u,v,hx,hy,he,ht⟩ := projectBaseLift hne hz
  refine ⟨S,r,d,ε,u,v,hx,hy,he,?_⟩
  rcases ht with hu | hv
  · exact Or.inl ⟨hu,projectBaseRelation hne hu he⟩
  have ha : MvPolynomial.rename (Equiv.swap 0 1) A ≠ 0 :=
    fun h => hne ((MvPolynomial.rename_eq_zero_iff_of_injective _ (Equiv.swap 0 1).injective).mp h)
  obtain ⟨p,hp,hd,hv',hc⟩ := projectBaseRelation ha hv ((swapA_eval A v u).trans he)
  exact Or.inr ⟨hv,p,hp,hd.trans (MvPolynomial.totalDegree_rename_le ..),hv',hc⟩

#print axioms projectBaseLiftBounded
end
end Buchi.S2
