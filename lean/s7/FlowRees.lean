import FlowCoeffs
import WittScale

open WittVector Polynomial Buchi.Witt
open scoped Ring
namespace Buchi.S7
noncomputable section
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- A uniform degree budget, with the Witt weight factored out. -/
def FlowDeg (σ : R →+* R[X]) (d : ℕ) (x : TruncatedWittVector p 22 R) : Prop :=
  ∀ i, (σ (x.coeff i)).natDegree ≤ d * p^i.val

namespace FlowDeg

private def rees (R : Type) [CommRing R] : Subring R[X][X] where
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

private def tag (σ : R →+* R[X]) (d : ℕ) (v : WittVector p R) :=
  scaleSlots p (X^d) (WittVector.map (C.comp σ) v)

variable {σ : R →+* R[X]} {x y : TruncatedWittVector p 22 R} {d e : ℕ}

private theorem lift_iff : FlowDeg σ d x ↔ ∃ v : WittVector p R,
    truncate 22 v = x ∧ tag σ d v ∈ (WittVector.map (p := p) (rees R).subtype).range := by
  constructor
  · intro h
    let v := WittVector.mk p (fun i => if hi : i < 22 then x.coeff ⟨i,hi⟩ else 0)
    have hv (i : ℕ) : (σ (v.coeff i)).natDegree ≤ d * p^i := by
      simp only [v,coeff_mk]
      split
      · next hi => exact h ⟨i,hi⟩
      · simp
    have hh (i : ℕ) : (tag σ d v).coeff i ∈ rees R := by
      intro n
      rw [tag,scaleSlots,coeff_mk,map_coeff,RingHom.comp_apply,← pow_mul,
        coeff_mul_C,coeff_X_pow]
      split
      · next he => simpa [he] using hv i
      · simp
    refine ⟨v,?_,WittVector.mk p (fun i => ⟨_,hh i⟩),WittVector.ext fun _ => rfl⟩
    apply TruncatedWittVector.ext
    intro i
    simp [v,coeff_truncate]
  · rintro ⟨v,rfl,w,hw⟩ i
    have h : (tag σ d v).coeff i.val ∈ rees R := by
      rw [← hw,map_coeff]
      exact (w.coeff i.val).property
    have hh := h (d*p^i.val)
    rw [tag,scaleSlots,coeff_mk,map_coeff,RingHom.comp_apply,← pow_mul,
      coeff_mul_C,coeff_X_pow,ite_eq_left rfl,one_mul] at hh
    rw [coeff_truncate]
    exact hh

omit [Fact p.Prime] in
theorem mono (hx : FlowDeg σ d x) (hle : d ≤ e) : FlowDeg σ e x :=
  fun i => (hx i).trans (Nat.mul_le_mul_right _ hle)

theorem add (hx : FlowDeg σ d x) (hy : FlowDeg σ d y) : FlowDeg σ d (x+y) := by
  obtain ⟨v,rfl,hv⟩ := lift_iff.mp hx
  obtain ⟨w,rfl,hw⟩ := lift_iff.mp hy
  refine lift_iff.mpr ⟨v+w,map_add _ _ _,?_⟩
  rw [tag,map_add,← scale_add]
  exact Subring.add_mem _ hv hw

theorem neg (hx : FlowDeg σ d x) : FlowDeg σ d (-x) := by
  obtain ⟨v,rfl,hv⟩ := lift_iff.mp hx
  refine lift_iff.mpr ⟨-v,map_neg _ _,?_⟩
  have h : tag σ d (-v) = -tag σ d v := by
    apply eq_neg_of_add_eq_zero_left
    rw [tag,tag,scale_add,← map_add,neg_add_cancel,map_zero,scale_eq,mul_zero]
  rw [h]
  exact Subring.neg_mem _ hv

theorem sub (hx : FlowDeg σ d x) (hy : FlowDeg σ d y) : FlowDeg σ d (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : FlowDeg σ d x) (hy : FlowDeg σ e y) : FlowDeg σ (d+e) (x*y) := by
  obtain ⟨v,rfl,hv⟩ := lift_iff.mp hx
  obtain ⟨w,rfl,hw⟩ := lift_iff.mp hy
  refine lift_iff.mpr ⟨v*w,map_mul _ _ _,?_⟩
  rw [tag,map_mul,pow_add,← scale_mul]
  exact Subring.mul_mem _ hv hw

theorem constant (h : flowMap p σ x = flowMap p C x) : FlowDeg σ 0 x := by
  intro i
  rw [← flowMap_coeff,h,flowMap_coeff,natDegree_C]
  exact Nat.zero_le _

theorem zero (σ : R →+* R[X]) (d : ℕ) : FlowDeg σ d (0 : TruncatedWittVector p 22 R) :=
  (constant (by simp)).mono (Nat.zero_le _)

theorem one (σ : R →+* R[X]) : FlowDeg σ 0 (1 : TruncatedWittVector p 22 R) :=
  constant (by simp)

theorem nat (σ : R →+* R[X]) (n : ℕ) :
    FlowDeg σ 0 (n : TruncatedWittVector p 22 R) :=
  constant (by simp)

theorem invNat (σ : R →+* R[X]) (n : ℕ) (hu : IsUnit (n : TruncatedWittVector p 22 R)) :
    FlowDeg σ 0 ((n : TruncatedWittVector p 22 R)⁻¹ʳ) := by
  apply constant
  rw [hu.map_ringInverse,hu.map_ringInverse,map_natCast,map_natCast]

theorem mul_const (hx : FlowDeg σ d x) (hy : FlowDeg σ 0 y) : FlowDeg σ d (x*y) :=
  hx.mul hy

theorem pow_const (hx : FlowDeg σ 0 x) (n : ℕ) : FlowDeg σ 0 (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one σ
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem prod {ι : Type} (s : Finset ι) (a : ι → TruncatedWittVector p 22 R)
    (ha : ∀ i, FlowDeg σ d (a i)) : FlowDeg σ (s.card*d) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,zero_mul,Finset.prod_empty]; exact one σ
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Nat.succ_mul,Nat.add_comm]
    exact (ha i).mul ih

theorem sum {ι : Type} (s : Finset ι) (a : ι → TruncatedWittVector p 22 R)
    (ha : ∀ i ∈ s, FlowDeg σ d (a i)) : FlowDeg σ d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero σ d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

end FlowDeg
#print axioms FlowDeg.mul
#print axioms FlowDeg.add
end
end Buchi.S7
