import InverseSubstitute
import InverseLowPoint
import InverseMass
import RawCost

open WittVector Polynomial Buchi.S6 Buchi.S9
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime]

section
variable {R L : Type} [CommRing R] [CommRing L]
local notation "W" => TruncatedWittVector p 22 R

def DilationDivides (ψ : R →+* L) (T : W) (z : L) : Prop :=
  teich22 p z ∣ flowMap p ψ T

private theorem teich22_times (z : L) (v : TruncatedWittVector p 22 L) (j : Fin 22) :
    (teich22 p z * v).coeff j = z ^ (p^j.val) * v.coeff j := by
  obtain ⟨a,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := L) v
  change (truncate 22 (teichmuller p z) * truncate 22 a).coeff j = _
  rw [← map_mul,coeff_truncate,coeff_truncate,← Buchi.Witt.scale_eq]
  rfl

/-- The first translated Witt vector is divisible by the original T
itself (the zeroth mark), regardless of the perturbations of S and Y. -/
theorem shifted_low {f : MvPolynomial XY k} (hf : lowTest k p 0 f = 0)
    (φ : k →+* R) (ψ : R →+* L) (T S : W) (Y : Fin 5 → W) (ξ η l : W)
    (z : L) (ht : DilationDivides ψ T z) :
    z ^ lowOrder p ∣ ψ (shiftedPoint φ T S Y ξ η l (MvPolynomial.rename slotEquiv f)) := by
  let S' := flowAt T S Y ξ (some none)
  have hdiv : T ∣ shiftT T S' η := by
    simpa [flowMark] using mark_shift_dvd T S' η l 0
  unfold DilationDivides at ht
  obtain ⟨a,ha⟩ := ht.trans (map_dvd (flowMap p ψ) hdiv)
  unfold shiftedPoint
  dsimp only
  rw [map_slotPoint]
  refine low_point hf _ _ _ _ ?_
  intro j
  rw [ha,teich22_times]
  exact dvd_mul_right _ _
end

variable (p : ℕ) (k : Type) [Field k] [Fact p.Prime] {ι : Type}
local notation "E" => elimInr (fun _ : ι => 22)
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "M" => MvPolynomial Slot 𝒮
local notation "v₀" => (aevalIdentity p (fun _ : ι => 22) k)
local notation "T₀" => (flowLift ∘ v₀)

set_option maxHeartbeats 900000 in
private theorem mass_lift (x : ι) (t : ι → ℕ) (ht : t x = 1) :
    let w (v : E) := t v.1.1 * p ^ v.1.2
    let ψ : M →+* (M)[X] := slotScale (slotScale C w) (fun _ : Slot => 0)
    DilationDivides ψ (T₀ x) (X : (M)[X]) := by
  intro w ψ
  unfold DilationDivides
  refine ⟨flowMap p C (T₀ x),?_⟩
  apply TruncatedWittVector.ext
  intro j
  rw [teich22_times,flowMap_coeff,flowMap_coeff]
  simp only [Function.comp_apply,flowLift,coeff_truncate,WittVector.map_coeff,
    aevalIdentity,WittVector.coeff_mk,dite_eq_left j.isLt,ψ,slotScale,
    MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coe_mapRingHom]
  erw [MvPolynomial.eval₂Hom_X']
  simp [w,ht]

private theorem nested_low {J : Type} (w : J → ℕ)
    (φ : k →+* MvPolynomial Slot (MvPolynomial J k))
    (T S ξ η l : TruncatedWittVector p 22 (MvPolynomial Slot (MvPolynomial J k)))
    (Y : Fin 5 → TruncatedWittVector p 22 (MvPolynomial Slot (MvPolynomial J k)))
    {f : MvPolynomial XY k} (hf : lowTest k p 0 f = 0)
    (ht : DilationDivides (slotScale (slotScale C w) (fun _ : Slot => 0)) T
      (X : (MvPolynomial Slot (MvPolynomial J k))[X]))
    (i : Index) (u : J →₀ ℕ)
    (hu : u ∈ ((shiftedPoint φ T S Y ξ η l
      (MvPolynomial.rename slotEquiv f)).coeff i).support) :
    lowOrder p ≤ Finsupp.weight w u := by
  have hl := shifted_low hf φ _ T S Y ξ η l _ ht
  generalize lowOrder p = n at hl ⊢
  exact nested_order (R := k) (ι := J) (w := w) (n := n) hl i u hu

/-- Every increment coefficient retains the initial first-vector order.
No charge cutoff or assumption that the labels are distinct is required. -/
theorem flowRow_mass (x y : ι) (r : Fin 5 → ι) (t : ι → ℕ) (ht : t x = 1)
    {f : MvPolynomial XY k} (hf : lowTest k p 0 f = 0) (i : Index)
    (u : E →₀ ℕ)
    (hu : u ∈ (flowRow p k x y (labelPhi p k x y r) (MvPolynomial.rename slotEquiv f) i).support) :
    lowOrder p ≤ slotMass p t u := by
  let w (v : E) := t v.1.1 * p ^ v.1.2
  rw [flowRow_shifted] at hu
  exact nested_low p k w
    (MvPolynomial.C.comp (MvPolynomial.C : k →+* 𝒮))
    (T₀ x) (T₀ y) (flowXi p 𝒮) (flowEta p 𝒮) (flowLam p 𝒮)
    (T₀ ∘ r) hf (mass_lift p k x t ht) i u hu

theorem flowRow_low [DecidableEq ι] (x y : ι) (r : Fin 5 → ι)
    {f : MvPolynomial XY k} (hf : lowTest k p 0 f = 0) (i : Index)
    (u : E →₀ ℕ)
    (hu : u ∈ (flowRow p k x y (labelPhi p k x y r) (MvPolynomial.rename slotEquiv f) i).support) :
    lowOrder p ≤ slotMass p (fun z : ι => if z = x then 1 else 0) u :=
  flowRow_mass p k x y r _ (by simp) hf i u hu

#print axioms flowRow_low
end
end Buchi.S7
