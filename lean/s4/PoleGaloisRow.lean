import PoleShift
import PhysicalOmega

/-! Galois transport of local pole rows before identifying the induced place. -/

open Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {K : Type} [Field K] [Algebra E K]

theorem Row.conj_threshold (b : Row K) (σ : K ≃ₐ[E] K)
    (m n r : ℕ) (Δ : Polynomial E) :
    (b.conj σ).threshold m n r Δ = b.threshold m n r Δ := by
  unfold Row.threshold Row.conj
  cases b.origin with
  | none => rfl
  | some z =>
    have he := eq_rootMultiplicity_map (p := Δ.map (algebraMap E K))
      (f := σ.toRingEquiv.toRingHom) σ.injective z
    rw [Polynomial.map_map, show σ.toRingEquiv.toRingHom.comp (algebraMap E K) =
      algebraMap E K from RingHom.ext (fun x => σ.commutes x)] at he
    exact congrArg (b.e * ·) he.symm

theorem Row.conj_origin (b : Row K) (σ : K ≃ₐ[E] K) (Δ : Polynomial E)
    (h : ∀ z, b.origin = some z → Polynomial.aeval z Δ = 0) :
    ∀ z, (b.conj σ).origin = some z → Polynomial.aeval z Δ = 0 := by
  intro z hz
  change b.origin.map σ = some z at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [Polynomial.aeval_algHom_apply σ, h y hy, map_zero]

local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable (b : Row K) (φ : K →ₐ[E] AA) (σ : K ≃ₐ[E] K) (τ : AA ≃ₐ[ℚ] AA)

theorem Row.conj_abscissa (hτ : ∀ z : K, τ (φ z) = φ (σ z)) :
    emb ((b.conj σ).extend φ.toRingHom).abscissa =
      Buchi.S3.conjugate τ (emb (b.extend φ.toRingHom).abscissa) := by
  rw [conjugate_series]
  unfold Row.abscissa Row.extend Row.conj
  cases b.origin with
  | none => simp
  | some z => simp [hτ]

theorem Row.conj_ordinate (hτ : ∀ z : K, τ (φ z) = φ (σ z)) :
    emb ((b.conj σ).extend φ.toRingHom).ordinate =
      Buchi.S3.conjugate τ (emb (b.extend φ.toRingHom).ordinate) := by
  rw [conjugate_series]
  apply congrArg (HahnSeries.ofPowerSeries ℤ AA)
  ext i
  simp only [Row.extend, Row.conj, PowerSeries.coeff_map]
  exact (hτ _).symm

theorem Row.conj_scale (_hτ : ∀ z : K, τ (φ z) = φ (σ z)) :
    emb ((b.conj σ).extend φ.toRingHom).scale =
      Buchi.S3.conjugate τ (emb (b.extend φ.toRingHom).scale) := by
  rw [conjugate_series]
  unfold Row.scale Row.extend Row.conj
  cases b.origin <;> simp

#print axioms Row.conj_abscissa
#print axioms Row.conj_ordinate
#print axioms Row.conj_scale
#print axioms Row.conj_threshold
#print axioms Row.conj_origin
end Buchi.S4.Window.NF.RR
