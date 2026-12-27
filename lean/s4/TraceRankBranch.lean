import TraceRankDvd

open AlgebraicFunctionFields.V Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
open scoped Classical
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
local notation "τ" => HahnSeries.ofPowerSeries ℤ AA
variable {E : IntermediateField ℚ AA} {K F : Type} [Field K] [Algebra E K]
  [Field F] [Algebra AA F]
  {a y f : F} {m n r : ℕ} {q : valuationSubringInProof AA F}
  {Δ : Polynomial E} {φ : K →ₐ[E] AA} {b : Row K}

/-- A normalized branch at a place of the function field. The pole
allowance applies only to the distinguished place. No completeness or
non-duplication of the branch list is required for the lower bound. -/
def Row.Realized (b : Row K) (φ : K →ₐ[E] AA) (a y : F)
    (q : valuationSubringInProof AA F) (r m n : ℕ) (Δ : Polynomial E) : Prop :=
  ∃ (P : valuationSubringInProof AA F) (ι : F →ₐ[AA] LaurentSeries AA),
    (∀ z : F, z ≠ 0 → (ι z).order = P.valuationIdentity z) ∧
    τ (b.extend φ.toRingHom).abscissa = τ (b.extend φ.toRingHom).scale * ι a ∧
    τ (b.extend φ.toRingHom).ordinate = τ (b.extend φ.toRingHom).scale * ι y ∧
    b.order = b.threshold m n (if P = q then r else 0) Δ

theorem Row.Realized.cut (hb : b.Realized φ a y q r m n Δ) :
    ∃ t, b.order = b.threshold m n t Δ := by
  obtain ⟨_,_,_,_,_,ho⟩ := hb
  exact ⟨_,ho⟩

theorem Row.Realized.dvd (hb : b.Realized φ a y q r m n Δ)
    (hd : Δ.natDegree ≤ m+n) (hq : q.valuationIdentity a < 0)
    (hf : f ∈ pImpl (Finsupp.single q (r:ℤ))) (N : Fin n → Polynomial AA)
    (hN : ∀ i, (N i).natDegree ≤ m)
    (he : aeval a (Δ.map E.val.toRingHom) * f = ∑ i, aeval a (N i) * y^i.val) :
    PowerSeries.X ^ b.order ∣ (b.extend φ.toRingHom).jetEval m N := by
  obtain ⟨P,ι,hv,hx,hy,ho⟩ := hb
  have hg := (b.extend φ.toRingHom).jetEval_germ N hN ι hx hy he
  have hs : -((if P = q then r else 0 : ℕ):ℤ) ≤ (ι f).order := by
    by_cases hz : f = 0
    · by_cases heq : P = q <;> simp [hz,heq]
    rw [hv f hz]
    simpa [Finsupp.single_apply,eq_comm] using (valuationIdentityIff_3 hz).mp hf P
  rw [ho,Row.threshold]
  cases h : b.origin with
  | none =>
    have hscale : (b.extend φ.toRingHom).scale = PowerSeries.X^b.e := by
      simp [Row.extend,Row.scale,h]
    rw [hscale] at hg hx
    simp only [Row.extend,Row.abscissa,h,Option.map_none,Option.elim_none,map_one] at hx
    rw [Option.elim_none,← natDegree_map_eq_of_injective E.val.toRingHom.injective]
    exact infinity_dvd (a := a) (f := f) (e := b.e) (Δ.map E.val.toRingHom)
      (natDegree_map_le.trans hd) ι hx.symm hs hg
  | some α =>
    have hscale : (b.extend φ.toRingHom).scale = 1 := by simp [Row.extend,Row.scale,h]
    rw [hscale,map_one,one_pow,one_mul] at hg
    simp only [Row.extend,Row.abscissa,Row.scale,h,Option.map_some,Option.elim_some,
      map_one,one_mul] at hx
    have hp : P ≠ q := by
      rintro rfl
      have ha : a ≠ 0 := by
        intro hz
        rw [hz,← map_zero (algebraMap AA F),P.algebraMapEqZero] at hq
        exact lt_irrefl _ hq
      rw [← hv a ha,← hx] at hq
      exact hq.not_ge (order_nonneg_series _)
    simp only [hp,ite_false,Nat.cast_zero,neg_zero] at hs
    have hφ : φ.toRingHom.comp (algebraMap E K) = E.val.toRingHom :=
      RingHom.ext fun c => φ.commutes c
    apply finite_dvd (a := a) (f := f) (e := b.e)
      φ.toRingHom (Δ.map (algebraMap E K)) α ι hx.symm hs
    rw [Polynomial.map_map,hφ]
    exact hg

#print axioms Row.Realized.dvd
end Buchi.S4.Window.NF.RR
