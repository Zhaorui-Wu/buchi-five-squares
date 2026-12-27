import Mathlib
open Polynomial

namespace Buchi.S9
variable {K : Type*} [Field K]

/-- Lift the identity on the residue field along K[t]/t^P → K, with
    the A-algebra structure prescribed by a given polynomial shift. -/
theorem smooth_coefficient_lift {A : Type*} [CommRing A] [Algebra A K]
    [Algebra.FormallySmooth A K] (P : ℕ) (hp : 0 < P)
    (τ : A →+* K[X]) (hτ : ∀ c, constantCoeff (τ c) = algebraMap A K c) :
    ∃ θ : K → K[X], (∀ u, (θ u).coeff 0 = u) ∧
      (∀ c : A, X^P ∣ θ (algebraMap A K c) - τ c) ∧
      (∀ u v, X^P ∣ θ (u+v) - (θ u + θ v)) ∧
      (∀ u v, X^P ∣ θ (u*v) - θ u * θ v) ∧
      (X^P ∣ θ 1 - 1) ∧ (X^P ∣ θ 0) := by
  let I : Ideal K[X] := Ideal.span {X^P}
  let q := Ideal.Quotient.mk I
  let : Algebra A K[X] := τ.toAlgebra
  have hI : I ≤ RingHom.ker (constantCoeff : K[X] →+* K) := by
    rw [ker_constantCoeff]
    exact Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self X hp.ne')
  let π : K[X] ⧸ I →ₐ[A] K :=
    { Ideal.Quotient.lift I constantCoeff (fun f hf => hI hf) with
      commutes' := hτ }
  have hπ : ∀ f : K[X], π (q f) = constantCoeff f := fun f => rfl
  have hs : Function.Surjective π := fun u => ⟨q (C u), by rw [hπ]; simp⟩
  have hk : IsNilpotent (RingHom.ker π.toRingHom) := by
    have hle : RingHom.ker π.toRingHom ≤ Ideal.span {q X} := by
      intro y
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
      intro hy
      change constantCoeff f = 0 at hy
      rw [constantCoeff_apply, ← X_dvd_iff] at hy
      obtain ⟨g,rfl⟩ := hy
      rw [Ideal.mem_span_singleton]
      exact ⟨q g, map_mul q X g⟩
    refine ⟨P, le_bot_iff.mp ((pow_le_pow_left' hle P).trans ?_)⟩
    rw [Ideal.span_singleton_pow, ← map_pow]
    have hz : q (X^P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    simp [hz]
  let η := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A K) π hs hk
  choose θ he using fun u => Ideal.Quotient.mk_surjective (η u)
  change ∀ u, q (θ u) = η u at he
  have hd : ∀ f g : K[X], q f = q g → X^P ∣ f - g := by
    intro f g h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h : f - g ∈ I)
  refine ⟨θ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [← constantCoeff_apply, ← hπ, he]
    exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A K) π hs hk u
  · intro c
    apply hd
    rw [he]
    exact η.commutes c
  · intro u v
    apply hd
    rw [he, map_add, map_add, he, he]
  · intro u v
    apply hd
    rw [he, map_mul, map_mul, he, he]
  · apply hd
    rw [he, map_one, map_one]
  · rw [← sub_zero (θ 0)]
    apply hd
    rw [he, map_zero, map_zero]

open scoped IntermediateField.algebraAdjoinAdjoin

/-- In the separating coordinate x, extend x ↦ x+t from k[x] first
    across its fraction field and then across a separable extension.
    The construction works in any characteristic and for any P > 0. -/
theorem coefficient_lift (k : Type*) [Field k] [Algebra k K] (P : ℕ)
    (x : K) [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set K)) K]
    (ht : Transcendental k x) (hp : 0 < P) :
    ∃ θ : K → K[X], (∀ u, (θ u).coeff 0 = u) ∧
      (X^P ∣ θ x - (C x + X)) ∧
      (∀ u v, X^P ∣ θ (u+v) - (θ u + θ v)) ∧
      (∀ u v, X^P ∣ θ (u*v) - θ u * θ v) ∧
      (X^P ∣ θ 1 - 1) ∧ (X^P ∣ θ 0) := by
  let A := Algebra.adjoin k ({x} : Set K)
  let S := IntermediateField.adjoin k ({x} : Set K)
  have : Algebra.FormallySmooth A S :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isSeparable S K
  have : Algebra.FormallySmooth A K := Algebra.FormallySmooth.comp A S K
  let τ := Algebra.adjoin.evalOfTranscendental x ht (C x + X)
  let π : K[X] →ₐ[k] K :=
    { constantCoeff with commutes' := by intro r; simp }
  let z : A := ⟨x, Algebra.self_mem_adjoin_singleton k x⟩
  have hz : τ z = C x + X := by
    have hgen : (algEquivOfTranscendental k x ht).symm z = X :=
      algEquivOfTranscendental_symm_gen x ht
    change aeval (C x + X) ((algEquivOfTranscendental k x ht).symm z) = _
    rw [hgen, aeval_X]
  have hc : π.comp τ = A.val := by
    apply AlgHom.adjoin_ext
    intro y hy
    have hyx := Set.mem_singleton_iff.mp hy
    subst y
    change constantCoeff (τ z) = x
    rw [hz]
    simp
  obtain ⟨θ,h0,he,ha,hm,h1,hz'⟩ := smooth_coefficient_lift (K := K) P hp
    τ.toRingHom (fun c => DFunLike.congr_fun hc c)
  refine ⟨θ,h0,?_,ha,hm,h1,hz'⟩
  rw [← hz]
  exact he z

#print axioms coefficient_lift
end Buchi.S9
