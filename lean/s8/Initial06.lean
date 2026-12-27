import AACDefinitions
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06
variable {r n p : ℕ} [Fact p.Prime] {K : Type} [Field K]
theorem Dzero (p : ℕ) [Fact p.Prime] {ι : Type} (dep : ι → ℕ)
    (Q : idealMvPowerSeries K dep) : D p K 0 Q = Q := by
  let A := idealMvPowerSeries K dep
  let cc : idealMvPowerSeries A dep →+* A := constantCoeff
  have h0 (l : ι) : WittVector.map cc (aevalIdentity p dep A l) = 0 := by
    apply WittVector.ext
    intro j
    rw [WittVector.map_coeff, WittVector.zero_coeff]
    simp only [aevalIdentity, WittVector.coeff_mk]
    split
    · exact MvPolynomial.constantCoeff_X (R := A) _
    · exact map_zero cc
  have h1 (l : ι) :
      WittVector.map cc (WittVector.map C (aevalIdentity p dep K l)) = aevalIdentity p dep K l := by
    apply WittVector.ext
    intro j
    simp [WittVector.map_coeff, cc]
  have he : cc.comp (isRelPrimeBind p dep K).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [isRelPrimeBind, ev, cc, MvPolynomial.algebraMap_eq]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        isRelPrimeBind, ev, aeval_X, Pi.add_apply, Pt.map, RingHom.id_apply]
      rw [← WittVector.map_coeff, map_add, h0, add_zero, h1]
      simp [aevalIdentity, i.2]
      rfl
  exact DFunLike.congr_fun he Q

theorem initial (Q : idealMvPowerSeries K (depInProof r n)) (hq : Q ≠ 0) :
    SupportedCondition (idealDep p 0 Q) Set.univ := by
  refine ⟨Q, Ideal.subset_span ⟨0, by simp [asIdealEqP], (Dzero _ _ _).symm⟩, hq, ?_⟩
  rw [MvPolynomial.mem_supported]
  exact Set.subset_univ _

#print axioms initial
end Arithmetic.WittCoordinateVanishing.Buchi06
