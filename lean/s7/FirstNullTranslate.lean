import FirstNullCofactor

open WittVector MvPolynomial
namespace Buchi.S7
noncomputable section
variable {K R L : Type} [CommRing K] [CommRing R] [CommRing L] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 R

/-- The translated two slots, with independent increments still present. -/
def shiftedPoint (φ : K →+* R) (T S : W) (Y : Fin 5 → W) (ξ η l : W) :=
  let S' := flowAt T S Y ξ (some none)
  slotPoint φ (shiftT T S' η) (shiftS T S' η l)

theorem scaled_base_not_dvd (g h a : L) (hh : ¬ g ∣ h) : ¬ g ∣ h + g^23*a := by
  intro hv
  have hm : g ∣ g^23*a := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 23 ≠ 0)) _
  exact hh (by simpa using dvd_sub hv hm)

theorem FreeSquare.shift [CharP R p] [CharP L p] [IsDomain L]
    {c : ℕ} {i : Fin 5} {f : MvPolynomial Slot K} (hf : FreeSquare p c i f)
    (φ : K →+* R) (ψ : R →+* L) (T S : W) (Y : Fin 5 → W) (ξ η l : W)
    (hp : 21 < p) (hξ : ξ.coeff 0 = 0)
    (g h a : L) (hg : Prime g) (hh : ¬ g ∣ h)
    (hy : ψ ((Y i).coeff 0) = g*h + g^24*a)
    (hd : teich22 p g ^ 24 ∣ flowMap p ψ (flowMark T S i - Y i ^ 2)) :
    g ^ c ∣ ψ (shiftedPoint φ T S Y ξ η l f) := by
  let S' := flowAt T S Y ξ (some none)
  let G := flowAt T S Y ξ (some (some i))
  let u := h + g^23*a
  have hb : G.coeff 0 = (Y i).coeff 0 := by
    change base22 p R G = _
    have hz : base22 p R ξ = 0 := hξ
    unfold G flowAt
    rw [flow_base _ _ _ _ _ hz, eval_X]
    rfl
  have hgu : (flowMap p ψ G).coeff 0 = g*u := by
    rw [flowMap_coeff,hb,hy]
    unfold u
    ring
  have hn : ξ^22 = 0 := by
    obtain ⟨x,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) ξ
    exact Buchi.Witt.base_nil x hξ 22
  have he : G^2 + (flowMark T S i - Y i ^ 2) ∣ flowMark (shiftT T S' η) (shiftS T S' η l) i := by
    rw [show G = _ from rfl, ← flow_squares T S Y ξ (factorial_unit22 p R hp) hn i]
    exact mark_shift_dvd _ _ _ _ _
  have hm := map_dvd (flowMap p ψ) he
  rw [map_add, map_pow] at hm
  conv_rhs at hm => simp only [flowMark,map_add,map_mul,map_natCast,map_pow]
  unfold shiftedPoint
  dsimp only
  rw [map_slotPoint]
  apply hf.descend _ (flowMap p ψ G) _ _ g u hg (scaled_base_not_dvd g h a hh) hgu
  refine dvd_trans ?_ (mul_dvd_mul_left _ hm)
  rw [mul_add]
  exact dvd_add (dvd_mul_left _ _) ((clear_gu _ g u hgu).trans (mul_dvd_mul_left _ hd))

#print axioms FreeSquare.shift
end
end Buchi.S7
