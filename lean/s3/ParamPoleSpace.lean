import ParamRecoverDegree
import PoleExceptional

/-! A common rational denominator for the entire pole linear system.
Multiplication by the denominator of v carries L((v)∞) into L(n(t)∞);
the latter is exhausted by the powers of t by a dimension count. -/

open Module IntermediateField Polynomial AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S3.Param
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

section Geometric
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] {t v c f : F} {n : ℕ}

theorem poly_mem_pole_system (ht : Transcendental k t)
    (p : k[X]) (h : p.natDegree ≤ n) :
    aeval t p ∈ pImpl (n • (natDegreeBound k t)⁻) := by
  by_cases hp : p = 0
  · rw [hp,map_zero]; exact zero_mem _
  have hn : aeval t p ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hp
  exact withZeroExpLeExpLe (nsmul_le_nsmul_left (negPart_nonneg _) h)
    ((addIff_4 hn).mpr (effective_eval ht p hp))

theorem pole_system_poly (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤)
    (hf : f ∈ pImpl (n • (natDegreeBound k t)⁻)) :
    ∃ p : k[X], p.natDegree ≤ n ∧ aeval t p = f := by
  let W := n • (natDegreeBound k t)⁻
  let e := (aeval (R := k) t).toLinearMap.comp (degreeLT k (n + 1)).subtype
  have hinj : Function.Injective e := fun _ _ h =>
    Subtype.ext (transcendental_iff_injective.mp ht h)
  have deg (p : ↥(degreeLT k (n+1))) : p.val.natDegree ≤ n := by
    by_cases h : p.val = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property))
  have he : e.range ≤ pImpl W := by
    rintro _ ⟨p,rfl⟩
    exact poly_mem_pole_system ht _ (deg p)
  have hd : W.degree = (n : ℤ) := by
    rw [show W = _ from rfl, map_nsmul, degreeEqFinrank ht, htop, IntermediateField.finrank_top]
    simp
  have hsize := canonicalHeightsLeDegree (D := W) (by rw [hd]; omega)
  rw [hd, canonicalHeights_2] at hsize
  have hr : e.range = pImpl W := by
    apply Submodule.eq_of_le_of_finrank_le he
    rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv k (n+1)).finrank_eq,
      finrank_pi, Fintype.card_fin]
    omega
  have h : f ∈ e.range := hr.symm ▸ (show f ∈ pImpl W from hf)
  obtain ⟨p,hp⟩ := h
  exact ⟨p.val,deg p,hp⟩

theorem pole_clear {W : Dv k F} (hv : v ≠ 0) (hc : c ≠ 0)
    (h₁ : c ∈ pImpl W) (h₂ : v*c ∈ pImpl W)
    (hf : f ∈ pImpl (natDegreeBound k v)⁻) : f*c ∈ pImpl W := by
  by_cases hz : f = 0
  · rw [hz,zero_mul]; exact zero_mem _
  rw [valuationIdentityIff_3 (mul_ne_zero hz hc)]
  intro p
  have hu := (valuationIdentityIff_3 hc).mp h₁ p
  have hb := (valuationIdentityIff_3 (mul_ne_zero hv hc)).mp h₂ p
  have hw := (valuationIdentityIff_3 hz).mp hf p
  change -max (-(natDegreeBound k v p)) 0 ≤ _ at hw
  rw [valuationIdentityIdentity_3] at hw
  rw [p.orderIdentity_2 hv hc] at hb
  rw [p.orderIdentity_2 hz hc]
  omega
end Geometric

variable {D : Type} [Field D] [Algebra AA D] [Algebra ℚ D] [IsScalarTower ℚ AA D]
  {t u v : D} {P : Plane} {x z : ℤ}

theorem pole_descent (ht : Transcendental AA t) (p : Polynomial AA)
    (hf : aeval t p ∈ ℚ⟮t⟯) :
    ∃ r : ℚ[X], r.map (algebraMap ℚ AA) = p := by
  obtain ⟨a,b,h⟩ := (mem_adjoin_simple_iff ℚ _).mp hf
  by_cases hb : aeval t b = 0
  · rw [hb,div_zero] at h
    refine ⟨0,?_⟩
    apply transcendental_iff_injective.mp ht
    rw [Polynomial.map_zero,map_zero,h]
  have hdiv : b ∣ a := by
    apply (map_dvd_map' (algebraMap ℚ AA)).mp
    refine ⟨p,?_⟩
    apply transcendental_iff_injective.mp ht
    rw [map_mul,aeval_map_algebraMap,aeval_map_algebraMap,mul_comm,(eq_div_iff hb).mp h]
  obtain ⟨r,hr⟩ := hdiv
  refine ⟨r,?_⟩
  apply transcendental_iff_injective.mp ht
  rw [aeval_map_algebraMap,h,hr,map_mul,mul_div_cancel_left₀ _ hb]

variable [submoduleInProof_4 AA D]

theorem PointedPlane.poleSpace (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (htr : Transcendental AA t)
    (htop : AA⟮t⟯ = ⊤) (hv : v ∈ ℚ⟮t⟯) :
    ∃ c : D, c ≠ 0 ∧ ∀ f : D, f ∈ pImpl (natDegreeBound AA v)⁻ → f ∈ ℚ⟮t⟯ →
      ∃ p : Polynomial ℚ, p.natDegree ≤ P.degreeOf 0 ∧ f = aeval t p / c := by
  obtain ⟨p,q,hp,hq,hq',he⟩ := recoverDegree htr htop hv h.trans_v (h.power ht).2.2.1.le
  have hc : aeval t q ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp (htr.of_tower_top ℚ))).mpr hq'
  have hmem (a : ℚ[X]) (ha : a.natDegree ≤ P.degreeOf 0) :
      aeval t a ∈ pImpl (P.degreeOf 0 • (natDegreeBound AA t)⁻) := by
    rw [← aeval_map_algebraMap AA]
    exact poly_mem_pole_system htr _ (by rwa [natDegree_map])
  have hqmem : aeval t q ∈ ℚ⟮t⟯ :=
    (mem_adjoin_simple_iff ℚ _).mpr ⟨q,1,by simp⟩
  refine ⟨_,hc,fun f hf hft => ?_⟩
  have h₁ := pole_clear h.trans_v.ne_zero hc (hmem q hq) (he.symm ▸ hmem p hp) hf
  obtain ⟨r,hr,hr'⟩ := pole_system_poly htr htop h₁
  obtain ⟨s,rfl⟩ := pole_descent htr r (by rw [hr']; exact mul_mem hft hqmem)
  rw [aeval_map_algebraMap] at hr'
  exact ⟨s,by simpa using hr,(eq_div_iff hc).mpr hr'.symm⟩

#print axioms PointedPlane.poleSpace
end
end Buchi.S4
