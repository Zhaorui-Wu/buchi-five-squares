import Denominator

open Buchi.Witt WittVector
namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section

variable {p : ℕ} [Fact p.Prime] {S T : Type} [CommRing S] [CommRing T]

def levelCost (p j : ℕ) := (j+1)*p^j

/-- The cleared j-th slot of X/Z. No division and no higher slots needed. -/
def slotNumer (z x : WittVector p S) (j : ℕ) : S :=
  (numer z (teichmuller p (z.coeff 0)) j * x).coeff j

theorem numer_map (f : S →+* T) (z t : S) (j : ℕ) :
    f (numer z t j) = numer (f z) (f t) j := by
  induction j <;> simp_all [numer]

theorem slotNumer_map (f : S →+* T) (z x : WittVector p S) (j : ℕ) :
    f (slotNumer z x j) = slotNumer (WittVector.map f z) (WittVector.map f x) j := by
  unfold slotNumer
  rw [← map_coeff, map_mul, numer_map, map_teichmuller, map_coeff]

theorem numer_scale (a z t : S) (j : ℕ) :
    numer (a*z) (a*t) j = a^j * numer z t j := by
  induction j with
  | zero => simp [numer]
  | succ j ih =>
    rw [numer, ih, ← mul_sub, mul_pow, numer, pow_succ]
    ring

theorem slotNumer_scale (r : S) (z x : WittVector p S) (j : ℕ) :
    slotNumer (teichmuller p r * z) (teichmuller p r * x) j =
    r ^ levelCost p j * slotNumer z x j := by
  have hb : (teichmuller p r * z).coeff 0 = r * z.coeff 0 := by
    rw [← scale_eq]
    simp [scaleSlots]
  unfold slotNumer
  rw [hb, map_mul, numer_scale, show ∀ a b c : WittVector p S,
    a^j*b*(a*c) = a^(j+1)*(b*c) from fun a b c => by ring,
    ← map_pow, ← scale_eq]
  simp [scaleSlots, levelCost, pow_mul]

theorem slotNumer_cancel [CharP S p] (z x : WittVector p S) (j : ℕ) :
    slotNumer z (z*x) j = z.coeff 0 ^ levelCost p j * x.coeff j := by
  have ht := denom z j
  have he := congrArg (fun u => (u * truncate (j+1) x).coeff ⟨j, Nat.lt_succ_self j⟩) ht
  simp only [← map_mul, coeff_truncate] at he
  unfold slotNumer
  rw [← mul_assoc, mul_comm _ z, he, ← map_pow, ← scale_eq]
  simp [scaleSlots, levelCost, pow_mul]

theorem slotNumer_congr {z x z' x' : WittVector p S} (j : ℕ)
    (hz : truncate (j+1) z = truncate (j+1) z')
    (hx : truncate (j+1) x = truncate (j+1) x') :
    slotNumer z x j = slotNumer z' x' j := by
  have h0 := congrArg (fun u => u.coeff (0 : Fin (j+1))) hz
  simp only [coeff_truncate, Fin.val_zero] at h0
  have he : truncate (j+1) (numer z (teichmuller p (z.coeff 0)) j * x) =
      truncate (j+1) (numer z' (teichmuller p (z'.coeff 0)) j * x') := by
    rw [map_mul, map_mul, numer_map, numer_map, hz, hx, h0]
  exact congrArg (fun u => u.coeff ⟨j,Nat.lt_succ_self j⟩) he

#print axioms slotNumer_cancel
end
end Arithmetic.WittCoordinateVanishing.Buchi06
