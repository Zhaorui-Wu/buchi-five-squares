import FlowPulse
import FlowShift

open WittVector
namespace Buchi.S7
noncomputable section
variable {R L : Type} [CommRing R] [CommRing L] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 R

/-- The finite Teichmüller monoid map on the actual 22 Witt slots. -/
def teich22 (p : ℕ) [Fact p.Prime] : R →* TruncatedWittVector p 22 R :=
  (truncate 22).toMonoidHom.comp (teichmuller p)

theorem flowMap_teich22 (f : R →+* L) (a : R) :
    flowMap p f (teich22 p a) = teich22 p (f a) := by
  change flowMap p f (truncate 22 (teichmuller p a)) = truncate 22 (teichmuller p (f a))
  rw [flowMap, RingHom.liftOfSurjective_comp_apply, RingHom.comp_apply, map_teichmuller]

/-- No division in the truncated Witt ring is needed: the extra factor
[u]^24 suffices because (gu) is the base coefficient of the shifted root. -/
theorem clear_gu [CharP R p] (a : W) (g u : R) (ha : a.coeff 0 = g*u) :
    a^2 ∣ teich22 p u ^ 24 * teich22 p g ^ 24 := by
  obtain ⟨x,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) a
  rw [← mul_pow, ← map_mul, mul_comm u, ← ha]
  exact (Buchi.Witt.clearSquare x 22).trans (pow_dvd_pow _ (by decide : 22+1 ≤ 24))

/-- The denominator-cleared square divides the final translated mark. -/
theorem square_after_shift [CharP R p] (T S : WittVector p R) (Y : Fin 5 → WittVector p R)
    (ξ η : WittVector p R) (l : R) (hp : 21 < p) (hξ : ξ.coeff 0 = 0)
    (i : Fin 5) (g u : R) (hy : (Y i).coeff 0 = g*u)
    (hd : teich22 p g ^ 24 ∣ truncate 22 (flowMark T S i - Y i ^ 2)) :
    wittFlow T S Y ξ (some (some i)) ^ 2 ∣ teich22 p u ^ 24 *
      flowMark (shiftT (truncate 22 T) (wittFlow T S Y ξ (some none)) (truncate 22 η))
        (shiftS (truncate 22 T) (wittFlow T S Y ξ (some none)) (truncate 22 η)
          (truncate 22 (teichmuller p l))) i := by
  have hb := (wittFlow_base T S Y ξ hξ (some (some i))).trans hy
  refine dvd_trans ?_ (mul_dvd_mul_left _ (wittFlow_shift_dvd T S Y ξ η l hp hξ i))
  rw [mul_add]
  exact dvd_add (dvd_mul_left _ _) ((clear_gu _ g u hb).trans (mul_dvd_mul_left _ hd))

theorem square_invert (a z : W) (u : R) (f : R →+* L) (hu : IsUnit (f u))
    (h : a^2 ∣ teich22 p u ^ 24 * z) :
    (flowMap p f a)^2 ∣ flowMap p f z := by
  have he := map_dvd (flowMap p f) h
  rw [map_pow, map_mul, map_pow, flowMap_teich22] at he
  have hv : IsUnit (teich22 p (f u) ^ 24) := (hu.map (teich22 p)).pow _
  exact he.trans (by simpa using mul_dvd_mul_right (isUnit_iff_dvd_one.mp hv) (flowMap p f z))

/-- Descend the divisibility after evaluating in the localization. -/
theorem cancel_away [IsDomain R] (g u z : R) (c : ℕ) (hg : Prime g) (hu : ¬ g ∣ u)
    (h : algebraMap R (Localization.Away u) g ^ c ∣ algebraMap R (Localization.Away u) z) :
    g ^ c ∣ z := by
  have hn : u ≠ 0 := fun hz => hu (hz.symm ▸ dvd_zero _)
  have hi := IsLocalization.injective (Localization.Away u)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  obtain ⟨q,hq⟩ := h
  obtain ⟨n,r,hr⟩ := IsLocalization.Away.surj u q
  apply hg.pow_dvd_of_dvd_mul_right c (show ¬ g ∣ u^n from fun h => hu (hg.dvd_of_dvd_pow h))
  refine ⟨r,hi ?_⟩
  rw [map_mul, hq, map_pow, mul_assoc, hr, map_mul, map_pow]

#print axioms clear_gu
#print axioms square_after_shift
#print axioms square_invert
#print axioms cancel_away
end
end Buchi.S7
