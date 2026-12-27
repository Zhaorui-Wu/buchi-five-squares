import ContactComposition

open MvPolynomial WittVector
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S10
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "R" => MvPolynomial XY k
local notation "W" => WittVector p (MvPolynomial XY k)

def gSlot (i : Fin 22) : XY := ⟨(0,i.val),i.isLt⟩

def gPulse (i : Fin 22) : W :=
  verschiebung^[i.val] (teichmuller p (X (gSlot i)))

private theorem pulse_at (x : R) (j n : ℕ) :
    (verschiebung^[j] (teichmuller p x)).coeff n = if n = j then x else 0 := by
  rcases lt_trichotomy n j with h | rfl | h
  · rw [iterate_verschiebung_coeff_eq_zero _ h, ite_eq_right h.ne]
  · simpa using iterate_verschiebung_coeff (teichmuller p x) n 0
  · rw [ite_eq_right h.ne']
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h.le
    rw [hd, iterate_verschiebung_coeff, teichmuller_coeff_pos p x d (by omega)]

theorem planeWitt_sum : planeWitt k p 0 = ∑ i : Fin 22, gPulse k p i := by
  apply WittVector.ext
  intro n
  have hs (m : ℕ) : Subsingleton {i | i ∈ (Finset.univ : Finset (Fin 22)) ∧
      (gPulse k p i).coeff m ≠ 0} := by
    have hv (i : Fin 22) (hi : (gPulse k p i).coeff m ≠ 0) : m = i.val := by
      by_contra h
      exact hi ((pulse_at k p _ _ _).trans (ite_eq_right h))
    exact ⟨fun a b => Subtype.ext (Fin.ext ((hv _ a.property.2).symm.trans (hv _ b.property.2)))⟩
  rw [sum_coeff_eq_coeff_sum (gPulse k p) hs, planeWitt, aevalIdentity, coeff_mk]
  by_cases hn : n < 22
  · let i : Fin 22 := ⟨n,hn⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [gPulse, pulse_at, ite_eq_left (show n = i.val from rfl), dite_eq_left hn]
      rfl
    · intro j _ hj
      exact (pulse_at k p _ _ _).trans (ite_eq_right (fun h => hj (Fin.ext h.symm)))
  · rw [dite_eq_right hn]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (pulse_at k p _ _ _).trans (ite_eq_right (by omega))

variable [CharP k p]

private theorem frob_teich (x : R) (i : ℕ) :
    WittVector.frobenius^[i] (teichmuller p x) = teichmuller p (x ^ p^i) := by
  apply WittVector.ext
  intro n
  rw [iterate_frobenius_coeff]
  cases n with
  | zero => rw [teichmuller_coeff_zero, teichmuller_coeff_zero]
  | succ n =>
    rw [teichmuller_coeff_pos p _ _ (Nat.succ_pos _), teichmuller_coeff_pos p _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]

/-- Each pair of shifted coordinates contributes at just one level. -/
theorem pulse_product (i j : Fin 22) (n : ℕ) :
    (gPulse k p i * gPulse k p j).coeff n =
      if n = i.val + j.val then
        X (gSlot i) ^ (p^j.val) * X (gSlot j) ^ (p^i.val) else 0 := by
  rw [gPulse, gPulse, iterate_verschiebung_mul, frob_teich, frob_teich, ← map_mul, pulse_at]

end
end Buchi.S6
