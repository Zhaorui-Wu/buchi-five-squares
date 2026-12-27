import TriOrder
import TriTop
import JointSlots

open Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Lattice
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ)
local notation "R" => MvPolynomial XY k
local notation "δ" => triScale k p

theorem tri_fill (a : XY →₀ ℕ) (u r : ℕ) : triDeg p (fill a u r) = triDeg p a := by
  rw [triDeg,fill,map_add,map_add,Finsupp.weight_single,Finsupp.weight_single]
  simp [triWeight,u0,v0]

theorem tri_extract (P : R) (a : XY →₀ ℕ) :
    ((δ P).coeff (triDeg p a)).coeff a = P.coeff a := by
  rw [triScale,triDeg,S9.slotScale_coeff,coeff_mul_C,coeff_X_pow,ite_eq_left rfl,one_mul]

theorem tri_base (P : R)
    (hs : ∀ z ∈ P.support, ∃ m n, z = Finsupp.single u0 m + Finsupp.single v0 n) :
    δ P = C P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨m,n,rfl⟩ := hs z hz
  rw [triScale,S9.slotScale_monomial,map_C,← map_mul,MvPolynomial.C_mul_monomial]
  rw [map_add,Finsupp.weight_single,Finsupp.weight_single]
  simp [triWeight,u0,v0]

/-- A chart satisfying the one-variable top-slot formulas has only one
leading monomial on every product omitting the freely varying base variable. -/
theorem tri_prod (E : R →ₐ[k] R) (h : XY → ℕ) (hE : TriGood p E h)
    (a : XY →₀ ℕ) (ha : a v0 = 0) :
    (δ (E (MvPolynomial.monomial a 1))).natDegree ≤ triDeg p a ∧
    ∃ c : k, c ≠ 0 ∧ (δ (E (MvPolynomial.monomial a 1))).coeff (triDeg p a) =
      MvPolynomial.monomial (a + Finsupp.single v0 (Finsupp.weight h a)) c := by
  induction a using Finsupp.induction with
  | zero =>
    refine ⟨?_,1,one_ne_zero,?_⟩ <;> simp [MvPolynomial.monomial_zero']
  | single_add i n a _ hn ih =>
    rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at ha
    have hi : i ≠ v0 := by
      rintro rfl
      exact hn (by simpa using ha.1)
    obtain ⟨hd,c,hc,he⟩ := ih ha.2
    obtain ⟨hf,b,hb,hg⟩ := hE i hi
    have hp : (δ (E (MvPolynomial.X i)) ^ n).natDegree ≤ n * triWeight p i :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left n hf)
    rw [MvPolynomial.monomial_single_add,map_mul,map_mul,map_pow,map_pow,map_add,
      show triDeg p (Finsupp.single i n) = n * triWeight p i by
        rw [triDeg,Finsupp.weight_single,smul_eq_mul]]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp hd),b^n*c,
      mul_ne_zero (pow_ne_zero _ hb) hc,?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hp hd,coeff_pow_of_natDegree_le hf,hg,he,
      MvPolynomial.monomial_pow,MvPolynomial.monomial_mul_monomial,map_add,Finsupp.weight_single,
      smul_add,Finsupp.smul_single,Finsupp.smul_single,Finsupp.single_add]
    simp only [smul_eq_mul,mul_one]
    congr 1
    ac_rfl

#print axioms tri_prod
#print axioms tri_base
end
end Buchi.S6
