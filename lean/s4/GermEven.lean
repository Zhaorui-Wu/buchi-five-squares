import GermScale

/-! Remove the square ideal using only the parity of the good prime
orders. No principal generator of the square ideal is needed. -/

open NumberField IsDedekindDomain UniqueFactorizationMonoid
namespace Buchi.S4
noncomputable section

theorem square_part_of_even {A : Type} [CommRing A] [IsDedekindDomain A]
    (I D : Ideal A) (hI : I ≠ ⊥) (hD : D ≠ ⊥)
    (he : ∀ p : HeightOneSpectrum A, ¬D ≤ p.asIdeal → Even (multiplicity p.asIdeal I)) :
    ∃ J R : Ideal A, I = J^2 * R ∧ R ∣ D := by
  classical
  let u := normalizedFactors I
  let v := normalizedFactors D
  let s := u.toFinset ∪ v.toFinset
  have hu : I = ∏ P ∈ s, P ^ u.count P :=
    (Ideal.prod_normalizedFactors_eq_self hI).symm.trans
      (Finset.prod_multiset_count_of_subset u s Finset.subset_union_left)
  have hv : D = ∏ P ∈ s, P ^ v.count P :=
    (Ideal.prod_normalizedFactors_eq_self hD).symm.trans
      (Finset.prod_multiset_count_of_subset v s Finset.subset_union_right)
  refine ⟨∏ P ∈ s, P ^ (u.count P / 2), ∏ P ∈ s, P ^ (u.count P % 2), ?_, ?_⟩
  · rw [hu, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  · rw [hv]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun P _ => pow_dvd_pow _ ?_
    by_cases hm : P ∈ v
    · have hp := Multiset.count_pos.mpr hm
      omega
    by_cases hn : P ∈ u
    · have ⟨hp,hle⟩ := (Ideal.mem_normalizedFactors_iff hI).mp hn
      have hn₀ : P ≠ ⊥ := fun hz => hI (bot_unique (hz ▸ hle))
      let p : HeightOneSpectrum A := ⟨P,hp,hn₀⟩
      have he' : Even (u.count P) := by
        change Even ((normalizedFactors I).count p.asIdeal)
        rw [HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hI]
        exact he p fun hd => hm ((Ideal.mem_normalizedFactors_iff hD).mpr ⟨hp,hd⟩)
      rw [Nat.even_iff.mp he']
      exact Nat.zero_le _
    · rw [Multiset.count_eq_zero.mpr hn]
      simp

variable {K : Type} [Field K] [NumberField K]

theorem scale_of_even (b : 𝓞 K) (hb : b ≠ 0) (D : Ideal (𝓞 K)) (hD : D ≠ ⊥)
    (he : ∀ p : HeightOneSpectrum (𝓞 K), ¬D ≤ p.asIdeal →
      Even (multiplicity p.asIdeal (Ideal.span {b})))
    (M : ℝ) (hM : 0 < M)
    (hsize : 2^(Module.finrank ℚ K) * Real.sqrt |(discr K:ℝ)| *
      Real.sqrt (Ideal.absNorm D:ℝ) < M^(Module.finrank ℚ K)) :
    ∃ c : K, c ≠ 0 ∧ IsIntegral ℤ (c^2*b) ∧ ∀ ψ : K →+* ℂ, ‖ψ (c^2*b)‖ ≤ M^2 := by
  obtain ⟨J,R,hj,hr⟩ := square_part_of_even _ D (mt Ideal.span_singleton_eq_bot.mp hb) hD he
  have hn : Ideal.absNorm R ≤ Ideal.absNorm D := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD)) (map_dvd Ideal.absNorm hr)
  refine scale_of_square_part b hb J R hj M hM (lt_of_le_of_lt ?_ hsize)
  gcongr

#print axioms scale_of_even
end
end Buchi.S4
