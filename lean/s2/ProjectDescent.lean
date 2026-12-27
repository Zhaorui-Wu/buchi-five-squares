import Mathlib

/-! Galois descent of a plane equation determined up to a unit. -/
namespace Buchi.S2
open MvPolynomial

theorem project_descent {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K]
    (G : MvPolynomial (Fin 2) K) (hG : G ≠ 0)
    (h : ∀ σ : K ≃ₐ[ℚ] K, Associated (MvPolynomial.map σ.toRingEquiv.toRingHom G) G) :
    ∃ U : MvPolynomial (Fin 2) ℚ, Associated (MvPolynomial.map (algebraMap ℚ K) U) G := by
  classical
  obtain ⟨j,hj⟩ := support_nonempty.mpr hG
  have hn := mem_support_iff.mp hj
  let u := MvPolynomial.C (σ := Fin 2) (G.coeff j)⁻¹
  let Q := u * G
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)).map MvPolynomial.C
  have ha : Associated Q G := associated_unit_mul_left G u hu
  have hq : Q.coeff j = 1 := by
    rw [show Q = C (G.coeff j)⁻¹ * G from rfl, coeff_C_mul, inv_mul_cancel₀ hn]
  have hf (σ : K ≃ₐ[ℚ] K) : MvPolynomial.map σ.toRingEquiv.toRingHom Q = Q := by
    obtain ⟨v,hv⟩ := (ha.map (MvPolynomial.map σ.toRingEquiv.toRingHom)).trans
      ((h σ).trans ha.symm)
    obtain ⟨r,_,hr⟩ := isUnit_iff_eq_C_of_isReduced.mp v.isUnit
    rw [hr, mul_comm] at hv
    have he := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff j) hv
    simp only [coeff_C_mul, coeff_map, hq, map_one, mul_one] at he
    simpa only [he, map_one, one_mul] using hv
  have hr : Q ∈ Set.range (MvPolynomial.map (σ := Fin 2) (algebraMap ℚ K)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro b hb
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hb
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    change σ.toRingEquiv.toRingHom (Q.coeff m) = _
    rw [← coeff_map, hf]
  obtain ⟨U,hU⟩ := hr
  exact ⟨U,hU.symm ▸ ha⟩

#print axioms project_descent
end Buchi.S2
