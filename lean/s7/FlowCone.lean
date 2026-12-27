import FirstNullCofactor
import WittScale

open Polynomial WittVector
open scoped Ring
namespace Buchi.S7
noncomputable section
variable {R A : Type} [CommRing R] [CommRing A] {p : ℕ} [Fact p.Prime]

/-- Outer degree is the available credit, inner degree the cost. -/
def flowCone (A : Type) [CommRing A] : Subring A[X][X] where
  carrier := {q | ∀ n, (q.coeff n).natDegree ≤ n}
  zero_mem' := by intro n; simp
  one_mem' := by intro n; rw [coeff_one]; split <;> simp
  add_mem' := by
    intro x y hx hy n
    rw [coeff_add]
    exact natDegree_add_le _ _ |>.trans (max_le (hx n) (hy n))
  neg_mem' := by
    intro x hx n
    rw [coeff_neg,natDegree_neg]
    exact hx n
  mul_mem' := by
    intro x y hx hy n
    rw [coeff_mul]
    apply natDegree_sum_le_of_forall_le
    intro ij hij
    exact natDegree_mul_le.trans ((Nat.add_le_add (hx ij.1) (hy ij.2)).trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).le)

theorem flowCone_X (A : Type) [CommRing A] : X ∈ flowCone A := by
  intro n
  rw [coeff_X]
  split <;> simp

theorem flowCone_C (a : A) : C (C a) ∈ flowCone A := by
  intro n
  rw [coeff_C]
  split <;> simp

theorem flowCone_pay {d e : ℕ} {a : A[X][X]} (h : X^d*a ∈ flowCone A) (hle : d ≤ e) :
    X^e*a ∈ flowCone A := by
  rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
  exact (flowCone A).mul_mem ((flowCone A).pow_mem (flowCone_X A) _) h

def coneW (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    Subring (TruncatedWittVector p 22 A[X][X]) :=
  (flowMap p (flowCone A).subtype).range

theorem coneW_iff (z : TruncatedWittVector p 22 A[X][X]) :
    z ∈ coneW p A ↔ ∀ j, z.coeff j ∈ flowCone A := by
  constructor
  · rintro ⟨w,rfl⟩ j
    rw [flowMap_coeff]
    exact (w.coeff j).property
  · intro hz
    refine ⟨TruncatedWittVector.mk p (fun j => ⟨_,hz j⟩),?_⟩
    apply TruncatedWittVector.ext
    intro j
    rw [flowMap_coeff]
    rfl

theorem teich22_scale (t : R) (x : TruncatedWittVector p 22 R) (j : Fin 22) :
    (teich22 p t * x).coeff j = t ^ (p^j.val) * x.coeff j := by
  obtain ⟨v,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) x
  change (truncate 22 (teichmuller p t) * truncate 22 v).coeff j = _
  rw [← map_mul,coeff_truncate,coeff_truncate,← Buchi.Witt.scale_eq]
  rfl

def FlowPay (β : R →+* A[X][X]) (d : ℕ) (z : TruncatedWittVector p 22 R) : Prop :=
  teich22 p (X^d) * flowMap p β z ∈ coneW p A

namespace FlowPay
variable {β : R →+* A[X][X]} {d e : ℕ} {x y : TruncatedWittVector p 22 R}

theorem iff : FlowPay β d x ↔ ∀ j : Fin 22, X^(d*p^j.val) * β (x.coeff j) ∈ flowCone A := by
  rw [FlowPay,coneW_iff]
  simp only [teich22_scale,← pow_mul,flowMap_coeff]

theorem mono (hx : FlowPay β d x) (hle : d ≤ e) : FlowPay β e x :=
  iff.mpr fun i => flowCone_pay (iff.mp hx i) (Nat.mul_le_mul_right _ hle)

theorem add (hx : FlowPay β d x) (hy : FlowPay β d y) : FlowPay β d (x+y) := by
  rw [FlowPay,map_add,mul_add]
  exact Subring.add_mem _ hx hy

theorem sub (hx : FlowPay β d x) (hy : FlowPay β d y) : FlowPay β d (x-y) := by
  rw [FlowPay,map_sub,mul_sub]
  exact Subring.sub_mem _ hx hy

theorem mul (hx : FlowPay β d x) (hy : FlowPay β e y) : FlowPay β (d+e) (x*y) := by
  rw [FlowPay,map_mul,pow_add,map_mul,mul_mul_mul_comm]
  exact Subring.mul_mem _ hx hy

theorem zero (β : R →+* A[X][X]) (d : ℕ) : FlowPay β d (0 : TruncatedWittVector p 22 R) := by
  rw [FlowPay,map_zero,mul_zero]
  exact Subring.zero_mem _

theorem one (β : R →+* A[X][X]) : FlowPay β 0 (1 : TruncatedWittVector p 22 R) := by
  rw [FlowPay,pow_zero,map_one,map_one,one_mul]
  exact Subring.one_mem _

theorem nat (β : R →+* A[X][X]) (n : ℕ) :
    FlowPay β 0 (n : TruncatedWittVector p 22 R) := by
  rw [FlowPay,pow_zero,map_one,one_mul,map_natCast]
  exact ⟨(n : TruncatedWittVector p 22 (flowCone A)),map_natCast _ _⟩

theorem invNat (β : R →+* R[X][X]) (n : ℕ) (hu : IsUnit (n : TruncatedWittVector p 22 R)) :
    FlowPay β 0 ((n : TruncatedWittVector p 22 R)⁻¹ʳ) := by
  have he : flowMap p β ((n : TruncatedWittVector p 22 R)⁻¹ʳ) =
      flowMap p (C.comp C) ((n : TruncatedWittVector p 22 R)⁻¹ʳ) := by
    rw [hu.map_ringInverse,hu.map_ringInverse,map_natCast,map_natCast]
  rw [FlowPay,pow_zero,map_one,one_mul,he,coneW_iff]
  intro j
  rw [flowMap_coeff]
  exact flowCone_C _

theorem prod {ι : Type} (s : Finset ι) (a : ι → TruncatedWittVector p 22 R)
    (ha : ∀ i, FlowPay β d (a i)) : FlowPay β (s.card*d) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,zero_mul,Finset.prod_empty]; exact one β
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Nat.succ_mul,Nat.add_comm]
    exact (ha i).mul ih

theorem sum {ι : Type} (s : Finset ι) (a : ι → TruncatedWittVector p 22 R)
    (ha : ∀ i ∈ s, FlowPay β d (a i)) : FlowPay β d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero β d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

end FlowPay

/-- A pure increment carrying credit e. -/
def FlowCredit (β : R →+* A[X][X]) (e : ℕ) (z : TruncatedWittVector p 22 R) : Prop :=
  ∃ v ∈ coneW p A, flowMap p β z = teich22 p (X^e) * v

variable {β : R →+* A[X][X]} {d e : ℕ} {x y : TruncatedWittVector p 22 R}

theorem FlowCredit.pow (hy : FlowCredit β e y) (n : ℕ) :
    FlowCredit β (e*n) (y^n) := by
  obtain ⟨v,hv,he⟩ := hy
  exact ⟨v^n,Subring.pow_mem _ hv _,by rw [map_pow,he,mul_pow,pow_mul,← map_pow]⟩

theorem FlowPay.credit (hx : FlowPay β (d+e) x) (hy : FlowCredit β e y) :
    FlowPay β d (x*y) := by
  obtain ⟨v,hv,he⟩ := hy
  rw [FlowPay,pow_add,map_mul] at hx
  rw [FlowPay,map_mul,he,← mul_assoc (flowMap p β x),mul_comm (flowMap p β x),
    ← mul_assoc,← mul_assoc]
  exact Subring.mul_mem _ hx hv

#print axioms FlowPay.credit
end
end Buchi.S7
