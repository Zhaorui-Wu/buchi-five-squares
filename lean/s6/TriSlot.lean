import ContactPair
import TriTop
import InverseCarry

open WittVector Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S6
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
local notation "W" => WittVector p R

theorem add_tail_mul (x y z : W) (i : Fin 22) :
    (x + y * tail i.val z).coeff i.val =
      x.coeff i.val + y.coeff 0 ^ (p ^ i.val) * z.coeff i.val := by
  let n := i.val
  let b := (tail n z).shift n
  have he : tail i.val z = verschiebung^[i.val] b := by
    apply eq_iterate_verschiebung
    intro j hj
    simp [tail,select,not_le.mpr hj]
  have hz : b.coeff 0 = z.coeff i.val := by simp [b,shift_coeff,tail,select,n]
  have h : ∀ j : Fin 22, j.val < i.val →
      (truncate 22 (y * tail i.val z)).coeff j = (0 : TruncatedWittVector p 22 R).coeff j := by
    intro j hj
    rw [coeff_truncate,he,mul_comm,iterate_verschiebung_mul_left,
      iterate_verschiebung_coeff_eq_zero _ hj,TruncatedWittVector.coeff_zero]

  have hc := S7.carry_eq (truncate 22 x) _ (truncate 22 x) 0 i (fun _ _ => rfl) h
  rw [← map_add,add_zero,TruncatedWittVector.coeff_zero,coeff_truncate,coeff_truncate,
    coeff_truncate,sub_self,sub_zero] at hc
  have hd : (y * tail i.val z).coeff i.val = y.coeff 0 ^ (p^i.val) * z.coeff i.val := by
    rw [he,← hz]
    simpa using iterate_verschiebung_mul_coeff y b 0 i.val
  rw [hd] at hc
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hc)

/-- Removing the current slot before an affine Witt change leaves just
the indicated scalar multiple of that slot as the correction. -/
theorem affine_slot (a V U c : W) (i : Fin 22) :
    (a * (V-U-c)).coeff i.val = (a * (init i.val V-U-c)).coeff i.val +
      a.coeff 0 ^ (p^i.val) * V.coeff i.val := by
  rw [← add_tail_mul]
  have he : V-U-c = (init i.val V-U-c) + tail i.val V := by
    rw [add_comm _ (tail i.val V),← add_sub_assoc,← add_sub_assoc,add_comm (tail i.val V),
      init_add_tail]
  rw [he,mul_add]
end

#print axioms affine_slot
end
end Buchi.S6
