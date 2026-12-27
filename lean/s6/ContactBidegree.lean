import ContactComposition

open MvPolynomial WittVector
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory

namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

private theorem first_scale (w : XY → ℕ) (r : ℕ)
    (hw : ∀ z : XY, z.1.1 = 0 → w z = r * p^z.1.2) :
    WittVector.map (aevalIdentity_26 w).toRingHom (planeWitt k p 0) =
      teichmuller p (Polynomial.X ^ r) * WittVector.map Polynomial.C (planeWitt k p 0) := by
  rw [← Buchi.Witt.scale_eq]
  apply WittVector.ext
  intro j
  simp only [map_coeff, Buchi.Witt.scaleSlots, coeff_mk, planeWitt, aevalIdentity]
  split
  · erw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aevalIdentity_26, aeval_X,
      hw _ rfl, pow_mul, mul_comm]
  · simp

/-- A square slot is bihomogeneous: scale the first vector by a
Teichmüller parameter to the power r (r = 1 or 0 for the two gradings). -/
theorem square_slot_homogeneous (w : XY → ℕ) (r : ℕ)
    (hw : ∀ z : XY, z.1.1 = 0 → w z = r * p^z.1.2) (j : ℕ) :
    IsWeightedHomogeneous w ((planeWitt k p 0 ^ 2).coeff j) (2 * (r*p^j)) := by
  let q := (planeWitt k p 0 ^ 2).coeff j
  let d := 2 * (r * p^j)
  have he : aevalIdentity_26 w q = Polynomial.C q * Polynomial.X^d := by
    change (aevalIdentity_26 w).toRingHom q = _
    unfold q
    rw [← map_coeff, map_pow, first_scale k p w r hw, mul_pow, ← map_pow, ← map_pow,
      ← Buchi.Witt.scale_eq, Buchi.Witt.scaleSlots, coeff_mk, map_coeff, mul_comm]
    rw [← pow_mul, ← pow_mul, show r*(2*p^j) = d from by unfold d; ac_rfl]
  classical
  have hd := congrArg (fun F => Polynomial.coeff F d) he
  simp only [aevalIdentityEqWeightedHomogeneous, Polynomial.coeff_C_mul_X_pow, ite_true] at hd
  intro a ha
  change Finsupp.weight w a = d
  by_contra h
  have hc := congrArg (fun F : MvPolynomial XY k => F.coeff a) hd
  apply ha
  simpa [coeff_weightedHomogeneousComponent, h] using hc.symm

private theorem square_var (i : XY) :
    IsWeightedHomogeneous (Lattice.xWeight p) (squareChange k p 0 (X i))
      (2 * Lattice.xWeight p i) ∧
    IsWeightedHomogeneous (Lattice.yWeight p) (squareChange k p 0 (X i))
      (Lattice.yWeight p i) := by
  rcases i with ⟨⟨b,j⟩,hj⟩
  erw [squareChange_zero, ev, aeval_X]
  fin_cases b
  · constructor
    · have h := square_slot_homogeneous k p (Lattice.xWeight p) 1
        (fun z hz => by simp [Lattice.xWeight,hz,baseWeight]) j
      rw [one_mul] at h
      exact h
    · have h := square_slot_homogeneous k p (Lattice.yWeight p) 0
        (fun z hz => by simp [Lattice.yWeight,hz]) j
      rw [zero_mul, mul_zero] at h
      exact h
  · let v : XY := ⟨(1,j),hj⟩
    change IsWeightedHomogeneous _ ((planeWitt k p 1).coeff j) (2 * Lattice.xWeight p v) ∧
      IsWeightedHomogeneous _ ((planeWitt k p 1).coeff j) (Lattice.yWeight p v)
    rw [planeWitt, aevalIdentityIdentity (dep := depInProof 2 22) (l := 1) hj,
      show 2 * Lattice.xWeight p v = Lattice.xWeight p v by simp [v,Lattice.xWeight]]
    exact ⟨isWeightedHomogeneous_X k (Lattice.xWeight p) v,
      isWeightedHomogeneous_X k (Lattice.yWeight p) v⟩

theorem square_monomial (a : XY →₀ ℕ) (c : k) :
    IsWeightedHomogeneous (Lattice.xWeight p) (squareChange k p 0 (monomial a c))
      (2 * Finsupp.weight (Lattice.xWeight p) a) ∧
    IsWeightedHomogeneous (Lattice.yWeight p) (squareChange k p 0 (monomial a c))
      (Finsupp.weight (Lattice.yWeight p) a) := by
  induction a using Finsupp.induction with
  | zero =>
    rw [← C_apply, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, map_zero, map_zero, mul_zero]
    exact ⟨isWeightedHomogeneous_C _ _,isWeightedHomogeneous_C _ _⟩
  | single_add i n a _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, map_add, map_add, Finsupp.weight_single,
      Finsupp.weight_single, smul_eq_mul, smul_eq_mul, Nat.mul_add, Nat.mul_left_comm 2 n]
    have h := square_var k p i
    exact ⟨(h.1.pow n).mul ih.1, (h.2.pow n).mul ih.2⟩

/-- Every surviving monomial comes from an actual input monomial with
the same second weight and half its first weight. Cancellation can remove
terms but cannot introduce new weight pairs. -/
theorem square_support (f : MvPolynomial XY k) (b : XY →₀ ℕ)
    (hb : b ∈ (squareChange k p 0 f).support) :
    ∃ a ∈ f.support, Finsupp.weight (Lattice.xWeight p) b =
      2 * Finsupp.weight (Lattice.xWeight p) a ∧
      Finsupp.weight (Lattice.yWeight p) b = Finsupp.weight (Lattice.yWeight p) a := by
  rw [mem_support_iff, f.as_sum, map_sum, coeff_sum] at hb
  have he := Finset.sum_eq_zero.mt hb
  push Not at he
  obtain ⟨a,ha,h⟩ := he
  have hw := square_monomial k p a (f.coeff a)
  exact ⟨a,ha,hw.1 h,hw.2 h⟩

end
end Buchi.S6
