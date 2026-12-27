import ProjectSlice
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-! The two algebraic facts used for (P). The padded size n is permitted
on the right because the first polynomial retains its exact degree. -/

open Polynomial
noncomputable section
namespace Buchi.S2
variable {R : Type*} [CommRing R] {A V : R[X]} {n : ℕ}

/-- After extending the coefficient ring to K[Z], the first polynomial
comes from K and the second has nonzero value at every constant Y. -/
theorem resultant_nonzero {K : Type*} [Field K] [IsAlgClosed K]
    (φ : R →+* K) (ψ : R →+* K[X]) (hφ : Function.Injective φ)
    (ha : A ≠ 0) (hv : V.natDegree ≤ n)
    (hA : A.map ψ = (A.map φ).map C)
    (hV : ∀ y : K, eval₂ ψ (C y) V ≠ 0) :
    A.resultant V A.natDegree n ≠ 0 := by
  have hs : (A.map φ).Splits := IsAlgClosed.splits _
  have hne : A.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr ha
  have hd : ((A.map φ).map C).natDegree = A.natDegree := by
    rw [natDegree_map_eq_of_injective C_injective, natDegree_map_eq_of_injective hφ]
  intro h
  have he := (resultant_map_map A V A.natDegree n ψ).trans
    ((congrArg ψ h).trans (map_zero _))
  rw [hA, ← hd, resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans hv) (hs.map C),
    hs.roots_map_of_injective C_injective, Multiset.map_map] at he
  have hl : ((A.map φ).map C).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr hne)
  have hp := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hl)
  obtain ⟨y,_,hy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp)
  apply hV y
  rw [← eval_map]
  exact hy

/-- The specialization needs no injectivity or preservation of degrees. -/
theorem resultant_at_common_zero {S : Type*} [CommRing S] (φ : R →+* S) (y : S)
    (hv : V.natDegree ≤ n) (hn : n ≠ 0)
    (hA : eval₂ φ y A = 0) (hV : eval₂ φ y V = 0) :
    φ (A.resultant V A.natDegree n) = 0 := by
  obtain ⟨p,q,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant A V le_rfl hv (.inr hn)
  have he := congrArg (eval₂ φ y) h
  simpa only [eval₂_add, eval₂_mul, eval₂_C, hA, hV, zero_mul, zero_add] using he.symm

local notation "B" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 3) ℤ
local notation "M" => MvPolynomial.X

private lemma mapeq {S : Type*} [CommRing S] (P : B) (φ ψ : B →+* S)
    (he : φ (M 0) = ψ (M 0)) : (sliceA P).map φ = (sliceA P).map ψ := by
  let f := (MvPolynomial.aeval ![C (M 0), X] : B →ₐ[ℤ] B[X]).toRingHom
  suffices (mapRingHom φ).comp f = (mapRingHom ψ).comp f by
    exact DFunLike.congr_fun this P
  ext i : 1
  · exact Subsingleton.elim _ _
  · fin_cases i <;> simp [f, he]

/-- The monicity hypothesis is only used via its immediate consequence:
V never specializes to the zero polynomial in Z, even at algebraic Y. -/
theorem project_resultant_ne_zero {P : B} {Q : T}
    (ha : sliceA P ≠ 0) (hv : (sliceV Q).natDegree ≤ n)
    (hne : ∀ {S : Type} [CommRing S] [Nontrivial S] (x y : S),
      MvPolynomial.aeval ![C x,C y,X] Q ≠ 0) :
    (sliceA P).resultant (sliceV Q) (sliceA P).natDegree n ≠ 0 := by
  let L := FractionRing B
  let K := AlgebraicClosure L
  let φ := (algebraMap L K).comp (algebraMap B L)
  let x := φ (M 0)
  letI : Algebra ℤ K[X] := Ring.toIntAlgebra K[X]
  let ψ := (MvPolynomial.aeval ![C x,X] : B →ₐ[ℤ] K[X]).toRingHom
  apply resultant_nonzero φ ψ ((algebraMap L K).injective.comp (IsFractionRing.injective _ _)) ha hv
  · rw [Polynomial.map_map]
    apply mapeq
    simp [ψ, x]
  · intro y h
    apply hne x y
    have he := sliceV_eval Q (C x) (C y) X
    dsimp only [ψ] at h
    simp only [MvPolynomial.aeval_eq_eval₂Hom] at he ⊢
    exact he.symm.trans h

theorem project_resultant_zero {P : B} {Q : T} {S : Type*} [CommRing S] {x y z : S}
    (hv : (sliceV Q).natDegree ≤ n) (hn : n ≠ 0)
    (ha : MvPolynomial.aeval ![x,y] P = 0) (hq : MvPolynomial.aeval ![x,y,z] Q = 0) :
    MvPolynomial.aeval ![x,z] ((sliceA P).resultant (sliceV Q) (sliceA P).natDegree n) = 0 :=
  resultant_at_common_zero (MvPolynomial.aeval ![x,z]).toRingHom y hv hn
    ((sliceA_eval P x y z).trans ha) ((sliceV_eval Q x y z).trans hq)

#print axioms project_resultant_ne_zero
#print axioms project_resultant_zero
end Buchi.S2
