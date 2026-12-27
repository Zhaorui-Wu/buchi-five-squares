import Mathlib

open PowerSeries

namespace Buchi.S4
noncomputable section

variable {k K : Type*} [Field k] [CharZero k] [Field K] [CharZero K]

/-- Prescribing any nonzero coefficient removes the sign ambiguity. -/
theorem germ_square_unique {u v : PowerSeries k} {a : k} (n : ℕ) (ha : a ≠ 0)
    (hu : coeff n u = a) (hv : coeff n v = a) (he : u^2 = v^2) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  rw [h, map_neg, hv] at hu
  exact False.elim (ha (CharZero.neg_eq_self_iff.mp hu))

/-- Hensel lifting for a specified nonzero square root of the constant term. -/
theorem germ_square (w : PowerSeries k) (a : k) (ha : a ≠ 0) (hw : constantCoeff w = a^2) :
    ∃! u : PowerSeries k, constantCoeff u = a ∧ u^2 = w := by
  let f : Polynomial (PowerSeries k) := Polynomial.X^2 - Polynomial.C w
  let I : Ideal (PowerSeries k) := Ideal.span {X}
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have he : f.eval (C a) ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [f, hw]
  have hd : IsUnit (f.derivative.eval (C a)) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp [f, ha]
  obtain ⟨u,hu,hu'⟩ := HenselianRing.is_henselian f hm (C a) he
    (hd.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C, sub_eq_zero] at hu'
  have hs : u^2 = w := by simpa [Polynomial.IsRoot, f, sub_eq_zero] using hu
  refine ⟨u, ⟨hu',hs⟩, ?_⟩
  rintro v ⟨hv,hv'⟩
  apply germ_square_unique 0 ha _ _ (hv'.trans hs.symm)
  · exact (coeff_zero_eq_constantCoeff_apply _).trans hv
  · exact (coeff_zero_eq_constantCoeff_apply _).trans hu'

/-- Even order is allowed when the first nonzero coefficient is the
specified square. The sign is selected at order n, not order zero. -/
theorem germ_square_even (w : PowerSeries k) (n : ℕ) (a : k) (ha : a ≠ 0)
    (ho : w.order = ↑(2*n : ℕ)) (hw : coeff (2*n) w = a^2) :
    ∃! u : PowerSeries k, coeff n u = a ∧ u^2 = w := by
  have ht : w.order.toNat = 2*n := by rw [ho, ENat.toNat_natCast]
  have hq : constantCoeff w.divXPowOrder = a^2 := by
    rw [constantCoeff_divXPowOrder, ht, hw]
  obtain ⟨q,⟨hq₀,hq₂⟩,_⟩ := germ_square w.divXPowOrder a ha hq
  have hu : coeff n (X^n * q) = a := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff_apply, hq₀]
      using coeff_X_pow_mul q n 0
  have hs : (X^n * q)^2 = w := by
    rw [mul_pow, hq₂, ← pow_mul, Nat.mul_comm n 2, ← ht, X_pow_order_mul_divXPowOrder]
  exact ⟨_, ⟨hu, hs⟩, fun v hv => germ_square_unique n ha hv.1 hu (hv.2.trans hs.symm)⟩


/-- A chosen branch for use in maps of coefficient fields. -/
def germSqrt (w : PowerSeries k) (a : k) (ha : a ≠ 0) (hw : constantCoeff w = a^2) :
    PowerSeries k :=
  (germ_square w a ha hw).exists.choose

theorem germSqrt_constant (w : PowerSeries k) (a : k) (ha : a ≠ 0)
    (hw : constantCoeff w = a^2) : constantCoeff (germSqrt w a ha hw) = a :=
  (germ_square w a ha hw).exists.choose_spec.1

theorem germSqrt_sq (w : PowerSeries k) (a : k) (ha : a ≠ 0)
    (hw : constantCoeff w = a^2) : (germSqrt w a ha hw)^2 = w :=
  (germ_square w a ha hw).exists.choose_spec.2

omit [CharZero k] in
/-- Coefficient extension, including arbitrary conjugate embeddings,
preserves the choice of sign even for roots of positive order. -/
theorem germ_square_map (σ : k →+* K) {w u : PowerSeries k} {v : PowerSeries K}
    {a : k} (n : ℕ) (ha : a ≠ 0) (hu : coeff n u = a) (hu₂ : u^2 = w)
    (hv : coeff n v = σ a) (hv₂ : v^2 = PowerSeries.map σ w) :
    PowerSeries.map σ u = v := by
  have hσ : σ a ≠ 0 := fun h => ha (σ.injective (h.trans (map_zero σ).symm))
  refine germ_square_unique n hσ ?_ hv ?_
  · rw [coeff_map, hu]
  · rw [← map_pow, hu₂, hv₂]

theorem germSqrt_map (σ : k →+* K) (w : PowerSeries k) (a : k)
    (ha : a ≠ 0) (hw : constantCoeff w = a^2) :
    PowerSeries.map σ (germSqrt w a ha hw) =
      germSqrt (PowerSeries.map σ w) (σ a)
        (fun h => ha (σ.injective (h.trans (map_zero σ).symm)))
        (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
          coeff_zero_eq_constantCoeff_apply, hw, map_pow]) := by
  refine germ_square_map σ 0 ha ?_ (germSqrt_sq w a ha hw) ?_ (germSqrt_sq _ _ _ _)
  · rw [coeff_zero_eq_constantCoeff_apply, germSqrt_constant]
  · rw [coeff_zero_eq_constantCoeff_apply, germSqrt_constant]

omit [CharZero k] in
/-- Two lifts of a rational series lying above conjugate choices of the
leading coefficient are coefficientwise conjugate. -/
theorem germ_square_conjugate [Algebra ℚ k] [Algebra ℚ K] (σ : k →ₐ[ℚ] K) (w : PowerSeries ℚ)
    {u : PowerSeries k} {v : PowerSeries K} {a : k} (n : ℕ) (ha : a ≠ 0)
    (hu : coeff n u = a) (hu₂ : u^2 = PowerSeries.map (algebraMap ℚ k) w)
    (hv : coeff n v = σ a) (hv₂ : v^2 = PowerSeries.map (algebraMap ℚ K) w) :
    PowerSeries.map σ.toRingHom u = v := by
  refine germ_square_map σ.toRingHom n ha hu hu₂ hv ?_
  rw [hv₂]
  ext i
  simp only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

#print axioms germ_square
#print axioms germ_square_even
#print axioms germSqrt_map
#print axioms germ_square_conjugate

end
end Buchi.S4
