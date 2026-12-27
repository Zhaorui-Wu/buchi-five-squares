import OddGenus
open AlgebraicFunctionFields.V Module IntermediateField
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E]

/-- The componentwise floor, including at negative odd pole orders. -/
def halfDiv (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (f : F) : Dv k F :=
  (natDegreeBound k f).mapRange (fun n => n / 2) (by decide)

omit [CharZero k] in
theorem halfDiv_apply (P : valuationSubringInProof k F) (f : F) :
    halfDiv k f P = P.valuationIdentity f / 2 := by
  rw [halfDiv, Finsupp.mapRange_apply, valuationIdentityIdentity_3]

variable [Algebra F E] [IsScalarTower k F E]

/-- A geometric field inclusion in Project 11 notation. -/
abbrev inclusion (k F E : Type) [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] :=
  EncPrimrecCondition.natDegreeNeEval (IsScalarTower.toAlgHom k F E)

open Polynomial in
/-- A single generating square root with nonsquare radicand suffices to
construct *all* data used by the quadratic genus calculation. -/
theorem radicalLayer {u : E} {f : F} (hs : u ^ 2 = algebraMap F E f)
    (hn : ∀ a : F, a ^ 2 ≠ f) (hg : F⟮u⟯ = ⊤) :
    Nonempty (Layer (inclusion k F E) u f (halfDiv k f)) := by
  have hu : u ≠ 0 := by
    intro he
    exact hn 0 ((algebraMap F E).injective (by rw [map_pow, map_zero, ← he, hs]))
  have hmin : X ^ 2 - C f = minpoly F u :=
    minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two hn)
      (by simp [hs]) (monic_X_pow_sub_C _ (by decide))
  have hi : IsIntegral F u := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hs]; exact isIntegral_algebraMap)
  have hd := IntermediateField.adjoin.finrank hi
  rw [hg, IntermediateField.finrank_top', ← hmin, natDegree_X_pow_sub_C] at hd
  let _ : Algebra.IsQuadraticExtension F E := ⟨hd⟩
  obtain ⟨τ, ht⟩ := minpoly.exists_algEquiv_of_root' hi.isAlgebraic
    (x := -u) (by rw [← hmin]; simp [hs])
  let L : F × F →ₗ[F] E :=
    { toFun := fun p => algebraMap F E p.1 + u * algebraMap F E p.2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp [Algebra.smul_def]; ring }
  have hin : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ hz
    change algebraMap F E a + u * algebraMap F E b = 0 at hz
    have ht' := congrArg τ hz
    rw [map_add, map_mul, ht, τ.commutes, τ.commutes, map_zero] at ht'
    have h2 : (2 : E) ≠ 0 := by
      have := charZero_of_injective_algebraMap (algebraMap k E).injective
      exact two_ne_zero
    have hb : (2:E) * (u * algebraMap F E b) = 0 := by linear_combination hz - ht'
    have hb' := (map_eq_zero (algebraMap F E)).1
      ((mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h2)).resolve_left hu)
    subst b
    simp at hz
    simp [hz]
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod, hd, Module.finrank_self])).mp hin
  refine ⟨⟨hu, by rw [← pow_two]; exact hs, ?_, fun P => halfDiv_apply P f,
    (LinearEquiv.ofBijective L ⟨hin,sur⟩).restrictScalars k, fun _ _ => rfl,
    τ.restrictScalars k, fun a => τ.commutes a, ht⟩⟩
  change finrank (⊥ : IntermediateField F E) E = 2
  rwa [IntermediateField.finrank_bot']

#print axioms radicalLayer
end Buchi.S4
