import JointSlots
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

open Polynomial Buchi.S9
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S11
noncomputable section

/-- The raw Witt degree on the actual constant-depth coefficient ring. -/
def actualScale (K ι : Type) [CommRing K] (p n : ℕ) :
    idealMvPowerSeries K (fun _ : ι => n+1) →+*
      (idealMvPowerSeries K (fun _ : ι => n+1))[X] :=
  slotScale C (fun v => p^v.1.2)

variable {K ι : Type} [CommRing K] (p n : ℕ)
local notation "V" => elimInr (fun _ : ι => n+1)
local notation "T" => idealMvPowerSeries K (fun _ : ι => n+1)

@[simp] theorem actualScale_C (c : K) :
    actualScale K ι p n (MvPolynomial.C c) = C (MvPolynomial.C c) := by
  simp [actualScale,slotScale]

@[simp] theorem actualScale_X (v : V) :
    actualScale K ι p n (MvPolynomial.X v) = X^(p^v.1.2) * C (MvPolynomial.X v) := by
  simp [actualScale,slotScale]

/-- The coefficient at the weight of a monomial retains its coefficient
    in the original polynomial, so it cannot disappear by cancellation. -/
theorem actual_weight_le (f : T) (a : V →₀ ℕ) (ha : a ∈ f.support) :
    Finsupp.weight (fun v => p^v.1.2) a ≤ (actualScale K ι p n f).natDegree := by
  apply le_natDegree_of_ne_zero
  intro hz
  have h := slotScale_coeff C (fun v : V => p^v.1.2) f a (Finsupp.weight (fun v => p^v.1.2) a)
  unfold actualScale at hz
  rw [hz,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_C_zero] at h
  exact MvPolynomial.mem_support_iff.mp ha (by simpa using h.symm)

variable [Fact p.Prime]

theorem actual_weight_eq (a : V →₀ ℕ) :
    asIdealEqP p 1 a * (p : ℝ)^n = (Finsupp.weight (fun v => p^v.1.2) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP,natDegreeBound,Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,
    Pi.one_apply,one_mul,Finset.sum_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ,pow_succ]
  field_simp
  norm_cast

theorem actual_degree_iff (f : T) (e : ℕ) :
    (actualScale K ι p n f).natDegree ≤ e*p^n ↔
      f ∈ submoduleDep p (fun _ : ι => n+1) K 1 (e:ℝ) := by
  have hp : 0 < (p : ℝ)^n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have ht (a : V →₀ ℕ) : asIdealEqP p 1 a ≤ (e:ℝ) ↔
      Finsupp.weight (fun v => p^v.1.2) a ≤ e*p^n := by
    rw [← mul_le_mul_iff_left₀ hp,actual_weight_eq]
    norm_cast
  constructor
  · intro h a ha
    exact (ht a).mpr ((actual_weight_le p n f a ha).trans h)
  · intro h
    exact slotScale_pure _ f _ (fun a ha => (ht a).mp (h ha))

theorem actual_degree (f : T) (e : ℕ) (h : (actualScale K ι p n f).natDegree ≤ e*p^n) :
    f ∈ submoduleDep p (fun _ : ι => n+1) K 1 (e:ℝ) :=
  (actual_degree_iff p n f e).mp h

#print axioms actual_weight_le
#print axioms actual_degree_iff
#print axioms actual_degree
end
end Buchi.S11
