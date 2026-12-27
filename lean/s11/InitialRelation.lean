import InputToLift

open scoped Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S9
namespace Buchi.S11

/-- Apply the common clearing factor before enlarging the multiplier bound.
    This retains the small cutoff needed for the initial relation. -/
private theorem clear_scaled {T S : Type} [CommRing T] [CommRing S]
    {τ : T →+* T[X]} {φ : T →+* S} {σ : S →+* S[X]} {s : Set S}
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (τ v).natDegree)
    {d m n : ℕ} (hcost : d + m ≤ n)
    {u x : T} {t : Set T} (hx : x ∈ bounded τ t d)
    (hu : ∀ g ∈ t, φ (u*g) ∈ scaledSpan σ s m) :
    φ (u*x) ∈ scaledSpan σ s n := by
  unfold bounded at hx
  induction hx using AddSubmonoid.closure_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add,map_add]; exact add_mem ha hb
  | mem a ha =>
    obtain ⟨g,hg,v,rfl,hv⟩ := ha
    have hv' : (σ (φ v)).natDegree ≤ n-m :=
      (hφ v).trans ((Nat.le_add_right _ _).trans (hv.trans (by omega)))
    rw [mul_left_comm,map_mul]
    have h := scaled_mul hv' (hu g hg)
    rwa [Nat.sub_add_cancel (by omega : m ≤ n)] at h

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
local notation "κ₈" => BuchiS8.kappa
local notation "λ₈" => BuchiS8.cost
local notation "d₀" => κ₈ + (λ₈ + 2*A₉) + 2

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

set_option maxHeartbeats 800000 in
/-- The initial nonzero ordinary relation, including its §7 clearing factor. -/
theorem initial_relation [IsAlgClosed k] (hp : R₉ ^ 22 < p)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    {S : Type} [CommRing S] (φ : PairSlots k 21 →+* S) (σ : S →+* S[X]) (s : Set S)
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
    {E₀ : Type} [Field E₀] (atPoint : k[X][X] →+* E₀)
    (U : k[X][X]) (hu : atPoint U ≠ 0)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i < 2^50*A₉)
    (h7 : ∀ i : Increments 21 →₀ ℕ, 2 * wt p i ≤ 6*S10.a*P₉ →
      φ (poweredPlane k p U *
        (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan σ s (2^50*A₉*P₉)) :
    ∃ B : k[X][X], B ≠ 0 ∧ (∀ i ∈ B.support, (B.coeff i).natDegree + i < R₉) ∧
      φ (poweredPlane k p B) ∈ scaledSpan σ s (R₉*P₉) := by
  have hp' : R₉ < p := lt_of_le_of_lt (Nat.le_self_pow (by decide) R₉) hp
  obtain ⟨G,hG,hraw⟩ := input_to_base p hp' f hn hd he
  obtain ⟨B,hb,db,hB⟩ := old_project p G hG hraw
  have hu' : U ≠ 0 := fun hz => hu (by rw [hz,map_zero])
  refine ⟨U*B,mul_ne_zero hu' hb,?_,?_⟩
  · have hdeg : (pairScale k 21 p (poweredPlane k p (U*B))).natDegree ≤
        (2^50*A₉ + d₀)*P₉ := by
      rw [map_mul,map_mul,Nat.add_mul]
      exact Polynomial.natDegree_mul_le_of_le
        (planeLift_degree p U _ (fun i hi => (du i hi).le))
        (planeLift_degree p B _ db)
    have hsmall : 2^50*A₉ + d₀ < R₉ := by decide +kernel
    exact fun i hi => (planeLift_degree_back p (Fact.out : p.Prime).pos (U*B) _ hdeg i hi).trans_lt
      hsmall
  · have ho := old_paid p (MvPolynomial.rename slotEquiv f) λ₈ _ (oldY_coeff k p)
    have hc := paid_bounded p _ ho (raw_reindex p f hd) hB
    have hcost : d₀*P₉ + 2*A₉*P₉ + 2^50*A₉*P₉ ≤ R₉*P₉ := by
      rw [← Nat.add_mul,← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide +kernel)
    rw [map_mul (poweredPlane k p)]
    refine clear_scaled hφ hcost hc ?_
    rintro _ ⟨i,hi,rfl⟩
    apply h7
    apply (Nat.mul_le_mul_left 2 hi).trans
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)

#print axioms initial_relation
end Buchi.S11
