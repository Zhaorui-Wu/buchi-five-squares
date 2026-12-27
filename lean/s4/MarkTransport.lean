import BranchCubic

/-! Transport of geometric places and marked cubics by a semilinear
    automorphism of a function field. No genus assumption is required. -/
open AlgebraicFunctionFields.V
namespace Buchi.S4
noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (σ : k ≃+* k) (τ : F ≃+* F)
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c))

include h in
theorem transport_constants_symm (c : k) :
    τ.symm (algebraMap k F c) = algebraMap k F (σ.symm c) := by
  apply τ.injective
  rw [τ.apply_symm_apply,h,σ.apply_symm_apply]

/-- The place above P evaluates a function z by evaluating τ⁻¹z at P. -/
def transportPlace : valuationSubringInProof k F ≃ valuationSubringInProof k F where
  toFun P :=
    ⟨P.1.comap τ.symm.toRingHom, P.2.1.comp τ.symm.surjective, fun c hc => by
      change P.1 (τ.symm (algebraMap k F c)) = 1
      rw [transport_constants_symm σ τ h]
      exact P.2.2 _ ((map_ne_zero _).mpr hc)⟩
  invFun P :=
    ⟨P.1.comap τ.toRingHom, P.2.1.comp τ.surjective, fun c hc => by
      change P.1 (τ (algebraMap k F c)) = 1
      rw [h]
      exact P.2.2 _ ((map_ne_zero _).mpr hc)⟩
  left_inv P := by
    apply Subtype.ext
    ext z
    change P.1 (τ.symm (τ z)) = P.1 z
    rw [τ.symm_apply_apply]
  right_inv P := by
    apply Subtype.ext
    ext z
    change P.1 (τ (τ.symm z)) = P.1 z
    rw [τ.apply_symm_apply]

theorem transportPlace_injective : Function.Injective (transportPlace σ τ h) :=
  (transportPlace σ τ h).injective

theorem transportPlace_val (P : valuationSubringInProof k F) (z : F) :
    (transportPlace σ τ h P).1 (τ z) = P.1 z := by
  change P.1 (τ.symm (τ z)) = P.1 z
  rw [τ.symm_apply_apply]

theorem transportPlace_order (P : valuationSubringInProof k F) (z : F) :
    (transportPlace σ τ h P).valuationIdentity (τ z) = P.valuationIdentity z := by
  rw [valuationSubringInProof.valuationIdentity, transportPlace_val]
  rfl

/-- The same pole bound at P and its transported place, in either direction. -/
theorem transportPlace_rr (P : valuationSubringInProof k F) (n : ℤ) (z : F) :
    τ z ∈ pImpl (Finsupp.single (transportPlace σ τ h P) n) ↔
      z ∈ pImpl (Finsupp.single P n) := by
  classical
  rw [withZeroIff, withZeroIff, (transportPlace σ τ h).surjective.forall]
  simp only [transportPlace_val, Finsupp.single_apply, Equiv.apply_eq_iff_eq]

namespace Mark

/-- Both the split cubic and the pole data are transported, with the
    constants acted on by σ and the functions acted on by τ. -/
def transport (M : Mark k F) : Mark k F where
  q := transportPlace σ τ h M.q
  x := τ M.x
  y := τ M.y
  a := σ M.a
  b := σ M.b
  ha := (map_ne_zero _).mpr M.ha
  hb := (map_ne_zero _).mpr M.hb
  hab := σ.injective.ne M.hab
  cubic := by rw [← map_pow, M.cubic, map_mul, map_mul, map_sub, map_sub, h, h]
  pole := (transportPlace_order σ τ h M.q M.x).trans M.pole
  regular := by
    intro P hP
    obtain ⟨Q,rfl⟩ := (transportPlace σ τ h).surjective P
    rw [transportPlace_order]
    exact M.regular Q (fun hQ => hP (congrArg _ hQ))

theorem transport_first (M : Mark k F) : (M.transport σ τ h).first = τ M.first := by
  rw [first, first, map_mul, h]
  rfl

end Mark

#print axioms transportPlace_order
#print axioms transportPlace_rr
#print axioms Mark.transport
end
end Buchi.S4
