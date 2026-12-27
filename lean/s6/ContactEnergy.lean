import ContactPulses

open MvPolynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open Buchi.S10
namespace Buchi.S6
noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime]
local notation "W" => WittVector p (MvPolynomial XY k)

private def EnergyOK (v : W) := ∀ n < 22, v.coeff n ∈ globalB k (energy p) (n*p^n)

private theorem energy_sum {ι : Type} (s : Finset ι) (v : ι → W)
    (h : ∀ i, EnergyOK (v i)) : EnergyOK (∑ i ∈ s, v i) := by
  classical
  have slope (z : W) (hz : EnergyOK z) (n : ℕ) (hn : n < 22)
      (j : ℕ) (hj : j ≤ n) : z.coeff j ∈ globalB k (energy p) (n*p^j) := by
    rw [global_mem_iff]
    intro a ha
    exact ((global_mem_iff ..).mp (hz j (hj.trans_lt hn)) a ha).trans
      (Nat.mul_le_mul_right _ hj)
  induction s using Finset.induction_on with
  | empty =>
    intro n _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    intro n hn
    exact shift_slot_bound_const p (energy p) _ _ ⟨n,hn⟩ n
      (slope _ (h i) n hn) (slope _ ih n hn)

private theorem energy_var (k : Type) [Field k] (p : ℕ) (v : XY) :
    X v ∈ globalB k (energy p) (energy p v) := by
  rw [X, globalB, monomial_mem_restrictSupport]
  left
  change Finsupp.weight (energy p) (Finsupp.single v 1) ≤ energy p v
  erw [Finsupp.weight_single, one_smul]

private theorem cost_pair (p i j : ℕ) :
    p^j * (i*p^i) + p^i * (j*p^j) = (i+j)*p^(i+j) := by
  rw [pow_add, add_mul]
  congr 1 <;> ac_rfl

variable [CharP k p]

private theorem energy_product (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 22) : EnergyOK (gPulse k p i * gPulse k p j) := by
  intro n _
  rw [pulse_product]
  split
  · next h =>
      subst n
      rw [← cost_pair]
      exact global_mul _ _ _ _ _
        (global_pow _ _ (energy_var k p (gSlot i)) _)
        (global_pow _ _ (energy_var k p (gSlot j)) _)
  · exact Submodule.zero_mem _

theorem square_slot_energy (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (hn : n < 22) :
    (planeWitt k p 0 ^ 2).coeff n ∈ globalB k (energy p) (n*p^n) := by
  rw [planeWitt_sum, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact energy_sum _ _ (fun i => energy_sum _ _ (energy_product k p i)) n hn

theorem square_energy (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : MvPolynomial XY k) (d : ℕ) (hf : ExpCardCondition (energy p) f d) :
    ExpCardCondition (energy p) (squareChange k p 0 f) d := by
  apply (global_mem_iff ..).mp
  refine weighted_subst (energy p) (energy p) (squareChange k p 0).toRingHom ?_ ?_ f d hf
  · intro c
    change squareChange k p 0 (C c) ∈ _
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    exact global_const _ _
  · rintro ⟨⟨b,j⟩,hj⟩
    erw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, squareChange_zero, ev, aeval_X]
    fin_cases b
    · exact square_slot_energy k p j hj
    · change (planeWitt k p 1).coeff j ∈ _
      rw [planeWitt, aevalIdentityIdentity (dep := depInProof 2 22) (l := 1) hj]
      exact energy_var k p _

end
end Buchi.S6
