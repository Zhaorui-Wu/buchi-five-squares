import FinalVertical

open Polynomial
namespace Buchi.S9
noncomputable section
variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S]

theorem bounded_degree (σ : S →+* S[X]) (s : Set S) (e : ℕ)
    {L : S} (h : L ∈ bounded σ s e) : (σ L).natDegree ≤ e := by
  unfold bounded at h
  induction h using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact natDegree_add_le_of_degree_le hx hy
  | mem x hx =>
    obtain ⟨g,_,u,rfl,hd⟩ := hx
    rw [map_mul]
    exact natDegree_mul_le.trans hd

variable (ρ : R →+* R[X]) (m p : ℕ)

/-- Setting the raw scaling parameter to one recovers the original polynomial. -/
theorem raw_at_one (hρ : ∀ r, (ρ r).eval 1 = r) (u : Slots R m) :
    (rawScale ρ m p u).eval 1 = u := by
  suffices (evalRingHom 1).comp (rawScale ρ m p) = RingHom.id _ from
    DFunLike.congr_fun this u
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro r
      change (rawScale ρ m p (MvPolynomial.C (C r))).eval 1 = MvPolynomial.C (C r)
      have h : rawScale ρ m p (MvPolynomial.C (C r)) =
          (ρ r).map (MvPolynomial.C.comp C) := by simp [rawScale]
      rw [h, ← map_one (MvPolynomial.C.comp C), eval_map_apply, hρ]
      rfl
    · simp [rawScale]
  · intro i
    simp [rawScale]

/-- Projection to the W-constant term commutes with scaling. -/
theorem raw_project (u : Slots R m) :
    rawScale ρ m p (MvPolynomial.C (MvPolynomial.constantCoeff u)) =
      (rawScale ρ m p u).map (MvPolynomial.C.comp MvPolynomial.constantCoeff) := by
  let π : Slots R m →+* Slots R m := MvPolynomial.C.comp MvPolynomial.constantCoeff
  suffices (rawScale ρ m p).comp π = (mapRingHom π).comp (rawScale ρ m p) from
    DFunLike.congr_fun this u
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro r
      have h : rawScale ρ m p (MvPolynomial.C (C r)) =
          (ρ r).map (MvPolynomial.C.comp C) := by simp [rawScale]
      simp only [RingHom.comp_apply, coe_mapRingHom, π, MvPolynomial.constantCoeff_C,
        h, Polynomial.map_map]
      congr 1
      ext z
      simp
    · simp [π,rawScale]
  · intro i
    simp [π,rawScale]

/-- If a contracted row is nonzero and constant in W modulo F, its
    W-constant coefficient supplies Q in (9.2). No degree assumptions
    on either Q or the quotient V are needed. -/
theorem first_projection [IsDomain R] (hρ : ∀ r, (ρ r).eval 1 = r)
    (F : R[X]) (hf : F ≠ 0) (e : ℕ) (L : Slots R m)
    (hnz : ¬ MvPolynomial.C F ∣ L) (hw : ∀ i, i ≠ 0 → F ∣ L.coeff i)
    (hd : (rawScale ρ m p L).natDegree ≤ e) :
    ∃ V : Slots R m, MvPolynomial.C (L.coeff 0) = L + MvPolynomial.C F * V ∧
      (rawScale ρ m p (MvPolynomial.C (L.coeff 0))).natDegree ≤ e ∧
      (rawScale ρ m p V).natDegree ≤ e ∧ ¬ F ∣ L.coeff 0 := by
  have hq : (rawScale ρ m p (MvPolynomial.C (MvPolynomial.constantCoeff L))).natDegree ≤ e := by
    rw [raw_project]
    exact natDegree_map_le.trans hd
  have hdiv : MvPolynomial.C F ∣ MvPolynomial.C (L.coeff 0) - L := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_of_ne_zero hi, zero_sub]
      exact dvd_neg.mpr (hw i hi)
  obtain ⟨V,hV⟩ := hdiv
  have h0 : ¬ F ∣ L.coeff 0 := by
    intro he
    apply hnz
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i = 0
    · exact hi.symm ▸ he
    exact hw i hi
  refine ⟨V, sub_eq_iff_eq_add'.mp hV, hq, ?_, h0⟩
  have hprod : (rawScale ρ m p (MvPolynomial.C F) * rawScale ρ m p V).natDegree ≤ e := by
    rw [← map_mul, ← hV, map_sub]
    exact (natDegree_sub_le _ _).trans (max_le hq hd)
  have hn : rawScale ρ m p (MvPolynomial.C F) ≠ 0 := by
    intro he
    have hz := raw_at_one ρ m p hρ (MvPolynomial.C F)
    rw [he, eval_zero] at hz
    exact hf ((MvPolynomial.C_injective _ _)
      (hz.symm.trans (map_zero MvPolynomial.C).symm))
  by_cases hv : rawScale ρ m p V = 0
  · simp [hv]
  rw [natDegree_mul hn hv] at hprod
  exact (Nat.le_add_left _ _).trans hprod

#print axioms first_projection
end
end Buchi.S9
