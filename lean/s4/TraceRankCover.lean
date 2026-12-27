import TraceRankRecover
import TraceRankBranch

open AlgebraicFunctionFields.V Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
open scoped Classical
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
local notation "τ" => HahnSeries.ofPowerSeries ℤ AA
variable {E : IntermediateField ℚ AA} {K F I : Type} [Field K] [Algebra E K]
  [Field F] [Algebra AA F] {a y f : F} {m n r : ℕ}
  {q P : valuationSubringInProof AA F} {Δ : Polynomial E}
  {φ : K →ₐ[E] AA} {b : Row K}

def Row.RealizedAt (b : Row K) (φ : K →ₐ[E] AA) (a y : F)
    (q : valuationSubringInProof AA F) (r m n : ℕ) (Δ : Polynomial E)
    (P : valuationSubringInProof AA F) : Prop :=
  ∃ ι : F →ₐ[AA] LaurentSeries AA,
    (∀ z : F, z ≠ 0 → (ι z).order = P.valuationIdentity z) ∧
    τ (b.extend φ.toRingHom).abscissa = τ (b.extend φ.toRingHom).scale * ι a ∧
    τ (b.extend φ.toRingHom).ordinate = τ (b.extend φ.toRingHom).scale * ι y ∧
    b.order = b.threshold m n (if P = q then r else 0) Δ

/-- Cover only the poles of the projection and zeros of the
discriminant. At every other place the integral equation suffices. -/
def Covers (b : I → Row K) (φ : K →ₐ[E] AA) (a y : F)
    (q : valuationSubringInProof AA F) (r m n : ℕ) (Δ : Polynomial E) : Prop :=
  ∀ P : valuationSubringInProof AA F, P.valuationIdentity a < 0 ∨
    0 < P.valuationIdentity (aeval a (Δ.map E.val.toRingHom)) →
      ∃ i, (b i).RealizedAt φ a y q r m n Δ P

theorem extend_dvd {b : I → Row K} (φ : K →ₐ[E] AA) (N : Fin n → Polynomial E)
    (hd : ∀ i, PowerSeries.X ^ (b i).order ∣ (b i).expand m N) :
    ∀ i, PowerSeries.X^(b i).order ∣
      ((b i).extend φ.toRingHom).jetEval m (fun j => (N j).map E.val.toRingHom) := by
  apply (below_extend_ker _ _ _).mp
  have he : vectorOf m (fun j => (N j).map E.val.toRingHom) =
      φ.toRingHom ∘ coeffVector K m N := by
    funext c
    rw [vectorOf,coeff_map,Function.comp_apply,coeffVector]
    exact (φ.commutes _).symm
  rw [he]
  funext i
  rw [← RingHom.map_mulVec,(below_kernel b N).mpr hd,Pi.zero_apply,map_zero,Pi.zero_apply]

theorem Row.RealizedAt.bound (hb : b.RealizedAt φ a y q r m n Δ P)
    (he : 0 < b.e) (hf : f ≠ 0) (hΔ : aeval a (Δ.map E.val.toRingHom) ≠ 0)
    (N : Fin n → Polynomial AA) (hN : ∀ i, (N i).natDegree ≤ m)
    (hEq : aeval a (Δ.map E.val.toRingHom) * f = ∑ i, aeval a (N i) * y^i.val)
    (hd : PowerSeries.X ^ b.order ∣ (b.extend φ.toRingHom).jetEval m N) :
    -(Finsupp.single q (r:ℤ) P) ≤ P.valuationIdentity f := by
  obtain ⟨ι,hv,hx,hy,ho⟩ := hb
  have hg := (b.extend φ.toRingHom).jetEval_germ N hN ι hx hy hEq
  rw [← hv f hf]
  rw [ho,Row.threshold] at hd
  cases h : b.origin with
  | none =>
    have hscale : (b.extend φ.toRingHom).scale = PowerSeries.X^b.e := by
      simp [Row.extend,Row.scale,h]
    rw [hscale] at hg hx
    simp only [Row.extend,Row.abscissa,h,Option.map_none,Option.elim_none,map_one] at hx
    rw [h,Option.elim_none,← natDegree_map_eq_of_injective E.val.toRingHom.injective] at hd
    have hu := infinity_regular (Δ.map E.val.toRingHom) he ι hx.symm hf hΔ hg hd
    simpa [Finsupp.single_apply,eq_comm] using hu
  | some α =>
    have hscale : (b.extend φ.toRingHom).scale = 1 := by simp [Row.extend,Row.scale,h]
    rw [hscale,map_one,one_pow,one_mul] at hg
    simp only [Row.extend,Row.abscissa,Row.scale,h,Option.map_some,Option.elim_some,
      map_one,one_mul] at hx
    have hφ : φ.toRingHom.comp (algebraMap E K) = E.val.toRingHom :=
      RingHom.ext fun c => φ.commutes c
    rw [h,Option.elim_some] at hd
    rw [← hφ,← Polynomial.map_map] at hΔ hg
    have hu := finite_regular φ.toRingHom _ α he ι hx.symm hf hΔ hg hd
    by_cases hp : P = q
    · subst P; rw [Finsupp.single_eq_same]; omega
    · simpa [hp] using hu

#print axioms Row.RealizedAt.bound
end Buchi.S4.Window.NF.RR
