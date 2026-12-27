import TraceFromRRSection

open Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF.RR
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {n : ℕ}

/-- Base change commutes with the companion construction and hence
    with its trace Gram determinant. -/
theorem map_gram_det {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : Fin n → R) :
    φ (planeGram p).det = (planeGram (fun i => φ (p i))).det := by
  have hc : φ.mapMatrix (planeCompanion p) = planeCompanion (fun i => φ (p i)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, planeCompanion,
      Matrix.of_apply]
    split_ifs <;> simp
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, planeGram, Matrix.of_apply,
    planeGram, Matrix.of_apply, ← hc, ← map_pow]
  simp [Matrix.trace]

variable {E K : IntermediateField ℚ AA}

theorem transport_gram_det (φ : E ≃ₐ[ℚ] K) (A : ℤ) (q : Fin n → Polynomial ℤ) :
    (planeGram (scaledOver E A q)).det.map φ.toRingEquiv.toRingHom =
      (planeGram (scaledOver K A q)).det := by
  have hs (i : Fin n) : (scaledOver E A q i).map φ.toRingEquiv.toRingHom =
      scaledOver K A q i := by
    rw [scaledOver,scaledOver,Polynomial.map_mul,Polynomial.map_C,map_pow,map_intCast,
      Polynomial.map_map,show φ.toRingEquiv.toRingHom.comp (algebraMap ℤ E) = algebraMap ℤ K
        from Subsingleton.elim _ _]
  exact (map_gram_det (mapRingHom φ.toRingEquiv.toRingHom) (scaledOver E A q)).trans
    (congrArg (fun p => (planeGram p).det) (funext hs))

variable {D : Type} [Field D] [Algebra AA D] {u v : D}
    (σ : AA ≃ₐ[ℚ] AA) (τ : D ≃+* D)
    (hτ : ∀ c, τ (algebraMap AA D c) = algebraMap AA D (σ c))
    (hv : τ v = v) (φ : E ≃ₐ[ℚ] K) (hφ : ∀ c : E, (φ c : AA) = σ c)

include hτ hv hφ in
theorem transport_eval (p : Polynomial E) :
    τ (aeval v (p.map E.val.toRingHom)) =
      aeval v ((p.map φ.toRingEquiv.toRingHom).map K.val.toRingHom) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,map_add,map_add,hp,hq,Polynomial.map_add,
      Polynomial.map_add,map_add]
  | monomial i c =>
    rw [Polynomial.map_monomial, Polynomial.map_monomial, Polynomial.map_monomial,
      ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul,
      aeval_C, aeval_C, aeval_X_pow, hτ, map_pow, hv]
    exact congrArg (fun z : AA => algebraMap AA D z * v^i) (hφ c).symm

include hτ hv hφ in
theorem transport_section (hu : τ u = u) (A : ℤ) (q : Fin n → Polynomial ℤ)
    (N : Fin n → Polynomial E) :
    τ (sectionValue A q v u N) =
      sectionValue A q v u (fun i => (N i).map φ.toRingEquiv.toRingHom) := by
  rw [sectionValue, sectionValue, map_div₀, transport_eval σ τ hτ hv φ hφ,
    transport_gram_det, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, transport_eval σ τ hτ hv φ hφ, map_pow, map_mul, map_intCast,hu]

#print axioms transport_section
end
end Buchi.S4.Window.NF.RR
