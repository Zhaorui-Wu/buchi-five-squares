import FirstNullTranslate
import FirstNullPaper

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open WittVector MvPolynomial
namespace Buchi.S7
noncomputable section
variable {K ι κ : Type} [Field K] {p : ℕ} [Fact p.Prime]

section
variable {D : Type} [CommRing D]
local notation "R₀" => MvPolynomial Slot D
local notation "W₀" => TruncatedWittVector p 22 R₀

private theorem flowMap_outer (φ : D →+* D) (z : TruncatedWittVector p 22 D) :
    flowMap p (MvPolynomial.map (σ := Slot) φ) (flowMap p C z) =
      flowMap p C (flowMap p φ z) := by
  apply TruncatedWittVector.ext
  intro k
  rw [flowMap_coeff,flowMap_coeff,flowMap_coeff,flowMap_coeff,map_C]

private theorem mapped_base (ψ : D →+* D) (z : TruncatedWittVector p 22 D) (g : D)
    (hz : flowMap p ψ z = teich22 p g ^ 24 * z) :
    ψ (z.coeff 0) = g^24*z.coeff 0 := by
  have hb := congrArg (base22 p D) hz
  rw [map_mul,map_pow] at hb
  rw [← flowMap_coeff]
  exact hb

private theorem extract_contact [IsDomain D] [CharP D p] {c : ℕ} {i : Fin 5}
    {f : MvPolynomial Slot K} (hf : FreeSquare p c i f) (hp : 21 < p)
    (φ : K →+* R₀) (ψ : D →+* D) (T S : W₀) (Y : Fin 5 → W₀) (ξ η l : W₀)
    (hξ : ξ.coeff 0 = 0) (g h : D) (pg : Prime g) (gh : ¬ g ∣ h)
    (eg : ψ g = g) (eh : ψ h = h) (A B : W₀)
    (ha : flowMap p (MvPolynomial.map ψ) A = teich22 p (C g)^24 * A)
    (hb : flowMap p (MvPolynomial.map ψ) B = teich22 p (C g)^24 * B)
    (hy : (Y i).coeff 0 = C g * C h + A.coeff 0)
    (hd : flowMark T S i - Y i ^ 2 = B) (I : Slot →₀ ℕ) :
    g ^ c ∣ ψ ((shiftedPoint φ T S Y ξ η l f).coeff I) := by
  have pn : ¬ (C g : R₀) ∣ C h := by
    intro hh
    exact gh (by simpa using map_dvd (constantCoeff : R₀ →+* D) hh)
  have hy' : MvPolynomial.map ψ ((Y i).coeff 0) = C g*C h + C g^24*A.coeff 0 := by
    rw [hy,map_add,map_mul,map_C,map_C,eg,eh,mapped_base _ _ _ ha]
  have hd' : teich22 p (C g) ^ 24 ∣ flowMap p (MvPolynomial.map ψ) (flowMark T S i - Y i ^ 2) :=
    ⟨B, by rw [hd,hb]⟩
  obtain ⟨q,hq⟩ := hf.shift φ _ T S Y ξ η l hp hξ (C g) (C h) _
    ((prime_C_iff Slot).mpr pg) pn hy' hd'
  have he := congrArg (fun F : R₀ => F.coeff I) hq
  rw [coeff_map, ← map_pow, coeff_C_mul] at he
  exact ⟨q.coeff I,he⟩
end

local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "R" => MvPolynomial Slot B
local notation "W" => TruncatedWittVector p 22 R

/-- The error label, lifted to the ring with independent flow increments. -/
def liftedError (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (j : κ) :
    TruncatedWittVector p 22 (MvPolynomial Slot (MvPolynomial E
      (idealMvPowerSeries K (fun _ : ι => 22)))) :=
  flowMap p C (truncate 22 (aevalIdentity p (fun _ : κ => 22) _ j))

theorem scale_liftedError (sel : κ → Bool) (j : κ) (hj : sel j = true) (g : A) :
    flowMap p (MvPolynomial.map (scaleErrors p sel (g^24)))
      (liftedError p K ι j) = teich22 p (C (C g))^24 * liftedError p K ι j := by
  let φ := scaleErrors p sel (g^24)
  have he : flowMap p φ (truncate 22 (aevalIdentity p (fun _ : κ => 22) A j)) =
      teich22 p (C g)^24 * truncate 22 (aevalIdentity p (fun _ : κ => 22) A j) := by
    rw [flowMap, RingHom.liftOfSurjective_comp_apply, RingHom.comp_apply]
    unfold φ
    rw [scaleErrors_witt, ite_eq_left hj, map_mul, map_pow, map_pow, map_pow]
    rfl
  rw [liftedError, flowMap_outer, he, map_mul, map_pow, flowMap_teich22]

private theorem distinct_base (g h : ι) (hgh : g ≠ h) :
    ¬ (C (baseSlot K g) : B) ∣ C (baseSlot K h) := by
  intro hd
  have he := map_dvd (constantCoeff : B →+* A) hd
  rw [constantCoeff_C,constantCoeff_C] at he
  exact hgh (congrArg (fun v : elimInr (fun _ : ι => 22) => v.1.1) (X_dvd_X.mp he))

variable [CharP K p]

/-- The free quotient label makes the localization denominator coprime to
the divisor. Both error equations are scaled before coefficient extraction. -/
theorem FreeSquare.scaled_contact {c : ℕ} {i : Fin 5} {f : MvPolynomial Slot K}
    (hf : FreeSquare p c i f) (hp : 21 < p) (φ : K →+* R)
    (T S : W) (Y : Fin 5 → W) (ξ η l : W) (hξ : ξ.coeff 0 = 0)
    (g h : ι) (hgh : g ≠ h) (sel : κ → Bool) (a b : κ)
    (ha : sel a = true) (hb : sel b = true)
    (hy : (Y i).coeff 0 = C (C (baseSlot K g)) * C (C (baseSlot K h)) +
      (liftedError p K ι a).coeff 0)
    (hd : flowMark T S i - Y i ^ 2 = liftedError p K ι b)
    (I : Slot →₀ ℕ) :
    C (baseSlot K g ^ c) ∣ scaleErrors p sel (baseSlot K g ^ 24)
      ((shiftedPoint φ T S Y ξ η l f).coeff I) := by
  rw [map_pow]
  exact extract_contact hf hp φ _ T S Y ξ η l hξ (C (baseSlot K g)) (C (baseSlot K h))
    ((prime_C_iff E).mpr X_prime) (distinct_base g h hgh) (by simp [scaleErrors])
    (by simp [scaleErrors]) _ _ (scale_liftedError sel a ha _) (scale_liftedError sel b hb _)
    hy hd I

/-- Only the base coordinate of the quotient equation is needed.
The mark equation, in contrast, holds through all 22 slots. -/
def SolvedMark (T S : W) (Y : Fin 5 → W) (g : ι) : Prop :=
  ∃ (i : Fin 5) (h : ι) (a b : κ), g ≠ h ∧
    (Y i).coeff 0 = C (C (baseSlot K g)) * C (C (baseSlot K h)) +
      (liftedError p K ι a).coeff 0 ∧
    flowMark T S i - Y i ^ 2 = liftedError p K ι b

theorem pair_of_free {c : ℕ} {f : MvPolynomial Slot K}
    (hf : ∀ i, FreeSquare p c i f) (hp : 21 < p) (φ : K →+* R)
    (T S : W) (Y : Fin 5 → W) (ξ η l : W) (hξ : ξ.coeff 0 = 0)
    (g₁ g₂ : ι) (h₁ : SolvedMark T S Y g₁) (h₂ : SolvedMark T S Y g₂)
    (I : Slot →₀ ℕ) (ρ : κ → MvPolynomial ι ℤ) (z : A)
    (he : restoreErrors p K ρ ((shiftedPoint φ T S Y ξ η l f).coeff I) = z)
    (hd : (Buchi.S9.slotScale (Buchi.S11.actualScale K ι p 21)
      (fun v : E => p^v.1.2) ((shiftedPoint φ T S Y ξ η l f).coeff I)).natDegree
        ≤ 20*BuchiS8.A*p^21)
    (hq : ∀ v ∈ ((shiftedPoint φ T S Y ξ η l f).coeff I).vars, (ρ v.1.1).totalDegree ≤ 2) :
    PairContact p K ρ z g₁ g₂ c := by
  have side (g : ι) (hs : SolvedMark T S Y g) :
      C (baseSlot K g ^ c) ∣ scaleErrors p (fun _ : κ => true) (baseSlot K g ^ 24)
        ((shiftedPoint φ T S Y ξ η l f).coeff I) := by
    obtain ⟨i,h,a,b,hgh,hy,hm⟩ := hs
    exact (hf i).scaled_contact hp φ T S Y ξ η l hξ g h hgh _ a b rfl rfl hy hm I
  exact ⟨_,_,_,he,hd,hq,side g₁ h₁,side g₂ h₂⟩

#print axioms FreeSquare.scaled_contact
#print axioms pair_of_free
end
end Buchi.S7
