import FirstNullSplit
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open WittVectorDegrees hiding aevalIdentity ev
open MvPolynomial Buchi.S11 Buchi.S9
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]

/-- The filtered Witt ring through level m, including the additive
inverses needed to substitute integral discrepancy equations. -/
def wittThrough (Φ : MulCompatibleAddSubgroups R) (m : ℕ) :
    MulCompatibleAddSubgroups (WittVector p R) where
  F d :=
    { carrier := {z | AnalyticAtCondition Φ d m z}
      zero_mem' := AnalyticAtCondition.aevalIff
      add_mem' := fun hx hy => AnalyticAtCondition.add hx hy
      neg_mem' := fun hx => AnalyticAtCondition.existsCharZeroIsAlgClosed hx }
  one := AnalyticAtCondition.ackMembership
  mul := fun ha hb => AnalyticAtCondition.mul ha hb

theorem wittThrough_mono (Φ : MulCompatibleAddSubgroups R) (hΦ : Monotone Φ.F)
    (m : ℕ) : Monotone (wittThrough p Φ m).F :=
  fun _ _ h _ hz => AnalyticAtCondition.mono hΦ hz h

variable (K : Type) [Field K] {ι κ : Type}
local notation "S" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "P" => p ^ 21
local notation "σ" => actualScale K ι p 21
local notation "E" => elimInr (fun _ : κ => 22)
local notation "A₇" => BuchiS8.A

/-- Ordinary degree d of an integral equation gives raw slot degree
d*p^j.  In particular a product equation costs only twice the error weight. -/
theorem equation_slot_degree (q : MvPolynomial ι ℤ) (d j : ℕ)
    (hq : q.totalDegree ≤ d) (hj : j < 22) :
    (σ ((aeval (aevalIdentity p (fun _ : ι => 22) K) q).coeff j)).natDegree ≤ d*p^j := by
  let raw := fun v : elimInr (fun _ : ι => 22) => p^v.1.2
  let u := fun v => (raw v : ℤ)
  let Φ := mvPolynomialInProof_14 K u
  let Ψ := wittThrough p Φ j
  have hc (c : ℤ) : algebraMap ℤ (WittVector p S) c ∈ Ψ.F 0 := Ψ.natAbsMvPolynomial c
  have hvar (i : ι) : aevalIdentity p (fun _ : ι => 22) K i ∈ Ψ.F 1 := by
    intro r hr
    have hr' := hr.trans_lt hj
    let v : elimInr (fun _ : ι => 22) := ⟨(i,r),hr'⟩
    rw [aevalIdentity, WittVector.coeff_mk, dite_eq_left hr', one_mul]
    have h : u v = (p:ℤ)^r := by simp [u, raw, v]
    rw [← h]
    exact mvPolynomialMembership_2 u v
  have h : aeval (aevalIdentity p (fun _ : ι => 22) K) q ∈ Ψ.F d := by
    apply Ψ.mvPolynomialLeSupport (wittThrough_mono p Φ (monotoneMvPolynomial u) j) hc
      (fun _ => 1) _ _ _ (fun i _ => hvar i)
    intro a ha
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, mul_one]
    exact_mod_cast (le_totalDegree ha).trans hq
  have he := h j le_rfl
  rw [← Nat.cast_pow, ← Nat.cast_mul] at he
  exact slotScale_pure raw _ _ (mvPolynomialIffPolynomialCondition.mp he)

variable [CharP K p] (ρ : κ → MvPolynomial ι ℤ)

/-- The multiplier budget, error-slot budget and restoration bounds are
consequences of a single joint degree bound and quadratic equations. -/
theorem restore_first (F : MvPolynomial E S) (U : S)
    (hd : (slotScale σ (fun v : E => p^v.1.2) F).natDegree ≤ 20*A₇*P)
    (hq : ∀ v ∈ F.vars, (ρ v.1.1).totalDegree ≤ 2)
    (hlow : ∀ a ∈ F.support, errorWeight p a < P → U ∣ F.coeff a) :
    FirstExpansion p K ρ (restoreErrors p K ρ F) U := by
  apply split_errors p K ρ F U (fun a ha => (weighted_error_coeff p K F a ha).trans hd) _ hlow
  intro a ha v hv
  exact equation_slot_degree p K _ 2 _
    (hq v ((mem_vars_iff_mem_support v).mpr ⟨a,ha,hv⟩)) v.2

theorem restore_first_degree (F : MvPolynomial E S)
    (hd : (slotScale σ (fun v : E => p^v.1.2) F).natDegree ≤ 20*A₇*P)
    (hq : ∀ v ∈ F.vars, (ρ v.1.1).totalDegree ≤ 2) :
    (σ (restoreErrors p K ρ F)).natDegree ≤ 40*A₇*P := by
  rw [restoreErrors_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  rw [map_mul]
  have dm := (weighted_error_coeff p K F a ha).trans hd
  have de := eqError_degree p K ρ a (fun v hv => equation_slot_degree p K _ 2 _
    (hq v ((mem_vars_iff_mem_support v).mpr ⟨a,ha,hv⟩)) v.2)
  rw [Nat.mul_assoc 20] at dm
  rw [Nat.mul_assoc 40]
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms equation_slot_degree
#print axioms restore_first
#print axioms restore_first_degree
end
end Buchi.S7
