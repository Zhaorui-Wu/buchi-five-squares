import FirstNullLocal

open WittVector MvPolynomial
namespace Buchi.S7
noncomputable section
variable {K R L : Type} [CommRing K] [CommRing R] [CommRing L] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 R

/-- Evaluate a two-label polynomial at the first 22 Witt slots. -/
def slotPoint (φ : K →+* R) (T S : W) : MvPolynomial Slot K →+* R :=
  eval₂Hom φ (fun v : Slot => (if v.1 then S else T).coeff v.2)

theorem map_slotPoint (φ : K →+* R) (ψ : R →+* L) (T S : W) (f : MvPolynomial Slot K) :
    ψ (slotPoint φ T S f) =
      slotPoint (ψ.comp φ) (flowMap p ψ T) (flowMap p ψ S) f := by
  suffices he : ψ.comp (slotPoint φ T S) =
      slotPoint (ψ.comp φ) (flowMap p ψ T) (flowMap p ψ S) from DFunLike.congr_fun he f
  refine MvPolynomial.ringHom_ext ?_ ?_
  · intro c
    simp [slotPoint]
  · rintro ⟨b,j⟩
    cases b <;> simp [slotPoint,flowMap_coeff]

abbrev SquareSlots := Fin 3 × Fin 22

def squareVar (p : ℕ) (K : Type) [CommRing K] (i : Fin 3) :
    TruncatedWittVector p 22 (MvPolynomial SquareSlots K) :=
  TruncatedWittVector.mk p (fun j => X (i,j))

/-- An actual polynomial divisibility test in the three free vectors
(G,Q,S), with the distinguished mark prescribed as G²Q. -/
def FreeSquare (p : ℕ) [Fact p.Prime] (c : ℕ) (i : Fin 5) (f : MvPolynomial Slot K) : Prop :=
  let G := squareVar p K 0
  let Q := squareVar p K 1
  let S := squareVar p K 2
  let j : TruncatedWittVector p 22 (MvPolynomial SquareSlots K) := i.val
  X ((0,0) : SquareSlots) ^ c ∣
    slotPoint C (G^2*Q - j * S - j^2) S f

theorem FreeSquare.specialize {c : ℕ} {i : Fin 5} {f : MvPolynomial Slot K}
    (hf : FreeSquare p c i f) (φ : K →+* R) (G T S : W)
    (hm : G^2 ∣ flowMark T S i) :
    G.coeff 0 ^ c ∣ slotPoint φ T S f := by
  obtain ⟨Q,hq⟩ := hm
  let V : Fin 3 → W := ![G,Q,S]
  let ψ := eval₂Hom φ (fun v : SquareSlots => (V v.1).coeff v.2)
  have hv (j : Fin 3) : flowMap p ψ (squareVar p K j) = V j := by
    apply TruncatedWittVector.ext
    intro k
    rw [flowMap_coeff]
    change ψ (X (j,k)) = _
    exact eval₂Hom_X' _ _ _
  have hφ : ψ.comp C = φ := RingHom.ext (fun x => by simp [ψ])
  have ht : G^2*Q - i.val*S - (i.val : W)^2 = T := by
    rw [← hq,flowMark]
    ring
  unfold FreeSquare at hf
  dsimp only at hf
  have h := map_dvd ψ hf
  rw [map_pow, map_slotPoint, hφ, map_sub, map_sub, map_mul, map_pow,
    map_mul, map_natCast, map_pow, map_natCast, hv, hv, hv] at h
  have h0 : ψ (X ((0,0) : SquareSlots)) = G.coeff 0 := by
    rw [show ψ = _ from rfl,eval₂Hom_X']
    rfl
  rw [h0] at h
  change G.coeff 0 ^ c ∣ slotPoint φ (G^2*Q - (i.val : W)*S - (i.val : W)^2) S f at h
  rwa [ht] at h

/-- Apply the free-cofactor identity after inverting u and descend back
through the prime g. No chosen square root or field closure is needed. -/
theorem FreeSquare.descend [IsDomain R] {c : ℕ} {i : Fin 5} {f : MvPolynomial Slot K}
    (hf : FreeSquare p c i f) (φ : K →+* R) (G T S : W)
    (g u : R) (hg : Prime g) (hu : ¬ g ∣ u) (hG : G.coeff 0 = g*u)
    (hm : G^2 ∣ teich22 p u ^ 24 * flowMark T S i) :
    g ^ c ∣ slotPoint φ T S f := by
  let ψ := algebraMap R (Localization.Away u)
  have h := square_invert G _ u ψ (IsLocalization.Away.algebraMap_isUnit u) hm
  rw [flowMark, map_add, map_add, map_mul, map_pow, map_natCast] at h
  have hv := hf.specialize (ψ.comp φ) (flowMap p ψ G) (flowMap p ψ T) (flowMap p ψ S) h
  rw [flowMap_coeff, hG, map_mul, mul_pow, ← map_slotPoint] at hv
  exact cancel_away g u _ c hg hu ((dvd_mul_right _ _).trans hv)

#print axioms FreeSquare.specialize
#print axioms FreeSquare.descend
end
end Buchi.S7
