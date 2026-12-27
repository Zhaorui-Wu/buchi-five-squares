import BranchLayer
import ThueEigenspace
import ThueVal

/-! For a simple-root polynomial f the local inequalities force all the
sections of a degree-j pullback except characters 0 and 1 to vanish. -/

open AlgebraicFunctionFields.V Module IntermediateField Buchi.S4
noncomputable section
namespace Buchi.S3.Thue

variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] [Field E] [Algebra k E] [submoduleInProof_4 k E]
  {m : EncPrimrecCondition k F k E} {D : Dv k F} {u : E} {f : F} {j : ℕ}

private lemma floorBound {v w d i n : ℤ}
    (hi : 0 ≤ i) (hin : i < n) (h : -(n*d) ≤ i*v + n*w)
    (hv : v ≤ 1 - n*d) : -(d - i*d) ≤ w := by
  by_contra! hn
  have ht := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hn) (hi.trans hin.le)
  linarith only [h, hin, ht, mul_le_mul_of_nonneg_left hv hi]

theorem sectionCoeff (hf : f ≠ 0) (hu : u^j = m.φ f)
    (hv : ∀ P : valuationSubringInProof k F, P.valuationIdentity f ≤ 1 - (j : ℤ) * D P)
    (i : Fin j) {b : F} (hb : u^i.val * m.φ b ∈ pImpl (m.pull D)) :
    b ∈ pImpl (D - i.val • D) := by
  by_cases h : b = 0
  · rw [h]
    exact zero_mem _
  have ht : f^i.val * b^j ∈ pImpl (j • D) := by
    rw [← m.pullIff_4, map_nsmul, map_mul, map_pow, map_pow, ← hu, pow_right_comm,
      ← mul_pow]
    exact powMembership_31 hb j
  rw [valuationIdentityIff_3 (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ h))] at ht
  rw [valuationIdentityIff_3 h]
  intro P
  specialize ht P
  rw [Finsupp.smul_apply, nsmul_eq_mul, P.orderIdentity_2 (pow_ne_zero _ hf)
    (pow_ne_zero _ h), ← zpow_natCast, ← zpow_natCast, P.valuationIdentityIdentity,
    P.valuationIdentityIdentity] at ht
  rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]
  exact floorBound (by positivity) (by exact_mod_cast i.isLt) ht (hv P)

variable [CharZero k] [Algebra F E] [IsScalarTower k F E]

private def pairMap (D : Dv k F) (u : E) :
    (pImpl D × pImpl (0 : Dv k F)) →ₗ[k] E where
  toFun b := algebraMap F E b.1 + u * algebraMap F E b.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k F E]; ring

omit [submoduleInProof_4 k E] [CharZero k] in
private theorem lowSection (hD : D.degree = 1) (i : Fin j) {b : F}
    (hb : b ∈ pImpl (D - i.val • D)) :
    u^i.val * algebraMap F E b ∈ (pairMap D u).range := by
  by_cases h : i.val = 0
  · simp only [h, zero_smul, sub_zero] at hb
    refine ⟨(⟨b,hb⟩,0), ?_⟩
    simp [pairMap, h]
  by_cases h' : i.val = 1
  · simp only [h', one_smul, sub_self] at hb
    refine ⟨(0,⟨b,hb⟩), ?_⟩
    simp [pairMap, h']
  have hneg : (D - i.val • D).degree < 0 := by
    rw [map_sub, map_nsmul, nsmul_eq_mul, hD, mul_one]
    omega
  rw [botIdentity_4 hneg, Submodule.mem_bot] at hb
  simp [hb]

theorem fewSections (hj : 0 < j) (hD : D.degree = 1)
    (hf : f ≠ 0) (hu : u^j = algebraMap F E f)
    (hmin : Polynomial.X^j - Polynomial.C f = minpoly F u) (ht : F⟮u⟯ = ⊤)
    (hv : ∀ P : valuationSubringInProof k F, P.valuationIdentity f ≤ 1 - (j : ℤ) * D P) :
    canonicalHeights_2 ((inclusion k F E).pull D) ≤ 3 := by
  let W := pImpl ((inclusion k F E).pull D)
  have hw (τ : E ≃ₐ[F] E) (z : E) (hz : z ∈ W) : τ z ∈ W :=
    stable (inclusion k F E) D (τ.restrictScalars k) (fun a => τ.commutes a) hz
  have hs : W ≤ (pairMap D u).range := by
    intro z hz
    obtain ⟨v, he, hc⟩ := kummer_components hj hu hmin ht W hw hz
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    exact lowSection hD i (sectionCoeff (m := inclusion k F E) hf hu hv i (hc i))
  have hr := canonicalHeightsLeDegree (show -1 ≤ D.degree by omega)
  refine (Submodule.finrank_mono hs).trans ((LinearMap.finrank_range_le _).trans ?_)
  rw [finrank_prod]
  change canonicalHeights_2 D + canonicalHeights_2 (0 : Dv k F) ≤ 3
  rw [canonicalHeightsEqOne_2]
  omega

open Polynomial AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory in
theorem kummerGenus {t : F} (ht : Transcendental k t) (hg : k⟮t⟯ = ⊤)
    {p : k[X]} (hp : p.Separable) (hdeg : p.natDegree = j) (hj : 4 ≤ j)
    (hu : u^j = algebraMap F E (aeval t p))
    (hmin : X^j - C (aeval t p) = minpoly F u) (htop : F⟮u⟯ = ⊤) :
    j - 2 ≤ genusImpl k E := by
  have hj' : 0 < j := by omega
  have hf : aeval t p ≠ 0 := fun h => ht ⟨p,hp.ne_zero,h⟩
  have hD : ((natDegreeBound k t)⁻).degree = 1 := by
    rw [degreeEqFinrank ht, hg, IntermediateField.finrank_top]
    norm_num
  have hv (P : valuationSubringInProof k F) := thueVal ht hg hp P
  simp only [hdeg] at hv
  have hsec := fewSections hj' hD hf hu hmin htop hv
  have hfin : (inclusion k F E).asIdealEqP = j := by
    have hi : IsIntegral F u := IsIntegral.of_pow (n := j) hj'
      (by rw [hu]; exact isIntegral_algebraMap)
    have he := IntermediateField.adjoin.finrank hi
    rw [htop, IntermediateField.finrank_top', ← hmin, natDegree_X_pow_sub_C] at he
    change finrank (⊥ : IntermediateField F E) E = j
    rwa [IntermediateField.finrank_bot']
  have h := degreeLeGenus ((inclusion k F E).pull (natDegreeBound k t)⁻)
  rw [EncPrimrecCondition.pullEqDegree, hfin, hD, mul_one] at h
  omega

#print axioms kummerGenus
end Buchi.S3.Thue
