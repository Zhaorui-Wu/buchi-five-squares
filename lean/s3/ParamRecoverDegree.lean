import GenusZeroDegree
import MordellReturnWindow

/-! Descend the degree bound without bounding any extension of constants.
A reduced rational numerator and denominator remain coprime after scalar
extension, hence each divides the corresponding geometric coordinate. -/

open IntermediateField Polynomial Module
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers

private theorem reduced {k E : Type} [Field k] [Field E] [Algebra k E] {t b : E}
    (ht : Transcendental k t) (hbt : b ∈ k⟮t⟯) :
    ∃ p q : k[X], q ≠ 0 ∧ b * aeval t q = aeval t p ∧ IsCoprime p q := by
  let e := (RatFunc.algEquivOfTranscendental t ht).symm
  let u : k⟮t⟯ := ⟨b,hbt⟩
  have he : e (AdjoinSimple.gen k t) = RatFunc.X :=
    e.eq_symm_apply.mp (Subtype.ext (RatFunc.algEquivOfTranscendental_X t ht).symm)
  obtain ⟨h,_⟩ := genusZeroDegreeEquiv e he u
  refine ⟨_,_,(e u).denom_ne_zero,?_,(e u).isCoprime_num_denom⟩
  simpa using congrArg (fun z : k⟮t⟯ => (z:E)) h

variable {E : Type} [Field E] [Algebra ℚ E] [Algebra AA E] [IsScalarTower ℚ AA E] {t b : E}

theorem recoverDegree {N : ℕ} (ht : Transcendental AA t) (htop : AA⟮t⟯ = ⊤)
    (hbt : b ∈ ℚ⟮t⟯) (hb : Transcendental AA b) (hd : finrank AA⟮b⟯ E ≤ N) :
    ∃ p q : ℚ[X], p.natDegree ≤ N ∧ q.natDegree ≤ N ∧ q ≠ 0 ∧
      b * aeval t q = aeval t p := by
  have ht' : Transcendental ℚ t := ht.of_tower_top (K := ℚ)
  obtain ⟨p,q,hq,h,hs⟩ := reduced (k := ℚ) ht' hbt
  obtain ⟨P,Q,hQ,H,hdeg,_⟩ := genusZeroDegreeExact ht htop b
  have hP : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at H
    have h₀ : aeval t Q ≠ 0 := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hQ
    exact mul_ne_zero hb.ne_zero h₀ H
  let f := Polynomial.mapRingHom (algebraMap ℚ AA)
  have hc : IsCoprime (f p) (f q) := hs.map f
  have hx : f p * Q = P * f q := by
    apply transcendental_iff_injective.mp ht
    simp only [_root_.map_mul,f,Polynomial.coe_mapRingHom,aeval_map_algebraMap,← h,← H]
    ring
  have hp' : f p ∣ P := hc.dvd_of_dvd_mul_right (hx ▸ dvd_mul_right (f p) Q)
  have hq' : f q ∣ Q := hc.symm.dvd_of_dvd_mul_left (hx.symm ▸ dvd_mul_left (f q) P)
  have hpdeg := (natDegree_le_of_dvd hp' hP).trans ((le_max_left _ _).trans (hdeg.le.trans hd))
  have hqdeg := (natDegree_le_of_dvd hq' hQ).trans ((le_max_right _ _).trans (hdeg.le.trans hd))
  refine ⟨p,q,?_,?_,hq,h⟩
  · simpa only [f,Polynomial.coe_mapRingHom,natDegree_map] using hpdeg
  · simpa only [f,Polynomial.coe_mapRingHom,natDegree_map] using hqdeg

#print axioms recoverDegree
end
end Buchi.S3.Param
