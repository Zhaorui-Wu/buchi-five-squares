import ParamFixed

/-! Galois descent for coordinates of a curve fixed along a transcendental parameter. -/

noncomputable section
namespace Buchi.S3.Param

open IntermediateField Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {r x : L}

/-- Automorphisms above the coefficient field commute with evaluation at fixed parameters. -/
theorem ratMap_transcendental (hr : Transcendental k r)
    (σ : k →+* k) (φ : L ≃+* L)
    (hφ : ∀ c, φ (algebraMap k L c) = algebraMap k L (σ c)) (hφr : φ r = r)
    (f : RatFunc k) :
    (RatFunc.algEquivOfTranscendental r hr (ratMap σ f) : L) =
      φ (RatFunc.algEquivOfTranscendental r hr f) := by
  have h : (algebraMap k L).comp σ = φ.toRingHom.comp (algebraMap k L) :=
    RingHom.ext fun c => (hφ c).symm
  have he (P : k[X]) : φ (aeval r P) = aeval r (P.map σ) := by
    calc
      _ = aeval (φ r) (P.map σ) := map_aeval_eq_aeval_map h P r
      _ = _ := by rw [hφr]
  rw [RatFunc.algEquivOfTranscendental_apply, RatFunc.algEquivOfTranscendental_apply,
    ratMap_num, ratMap_denom, map_div₀, he, he]

variable [CharZero k] [CharZero L]

/-- Descend the coordinate to a reduced pair over the rationals. -/
theorem rat_fixed_graph [IsGalois ℚ k] (hr : Transcendental k r) (hx : x ∈ k⟮r⟯)
    (hσ : ∀ σ : k ≃ₐ[ℚ] k, ∃ φ : L ≃+* L,
      (∀ c, φ (algebraMap k L c) = algebraMap k L (σ c)) ∧ φ r = r ∧ φ x = x) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ x * aeval r q = aeval r p ∧ IsCoprime p q := by
  let e := RatFunc.algEquivOfTranscendental r hr
  let f := e.symm ⟨x, hx⟩
  have hf : (e f : L) = x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hfix (σ : k ≃ₐ[ℚ] k) : ratMap σ.toRingEquiv.toRingHom f = f := by
    obtain ⟨φ, hφ, hφr, hφx⟩ := hσ σ
    apply e.injective
    apply Subtype.ext
    exact (ratMap_transcendental hr σ.toRingEquiv.toRingHom φ hφ hφr f).trans
      ((congrArg φ hf).trans (hφx.trans hf.symm))
  obtain ⟨g, hg, -, -⟩ := rat_fixed f hfix
  have hxg := hf.symm
  rw [← hg, RatFunc.algEquivOfTranscendental_apply, ratMap_num, ratMap_denom,
    aeval_map_algebraMap, aeval_map_algebraMap] at hxg
  have hq : aeval r g.denom ≠ 0 := by
    rw [← aeval_map_algebraMap k]
    exact (map_ne_zero_iff _ (transcendental_iff_injective.mp hr)).mpr
      (g.monic_denom.map (algebraMap ℚ k)).ne_zero
  exact ⟨g.num, g.denom, g.denom_ne_zero, (eq_div_iff hq).mp hxg, g.isCoprime_num_denom⟩

#print axioms rat_fixed_graph

end Buchi.S3.Param
