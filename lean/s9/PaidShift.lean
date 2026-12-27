import ChargeExact
import RepeatShift

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Increments 21) k)

/-- Integral linear combinations of derivatives within the charge cutoff. -/
def paid (n : ℕ) := AddSubgroup.closure (charged p f n)

omit [Fact p.Prime] in
private theorem tag_cost (l : Bool) (a : Increments 21 →₀ ℕ) :
    Finsupp.weight (bothCost p) (a.mapDomain (fun i => (l,i))) = wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
  · change Finsupp.weight (fun i : Increments 21 => cost p i.1 i.2.val) a = _
    simp [Finsupp.weight_eq_sum, wt, mul_comm]
  · simp
  · simp [add_mul]

/-- A repeated shift charges only its own increment in addition to the
    previous cutoff. The change of coefficients is integral. -/
theorem paid_shift {g : PairSlots k 21} {n m : ℕ} (hg : g ∈ paid p f n)
    (b : Increments 21 →₀ ℕ) (hb : wt p b ≤ m) :
    (fullShift k p g).coeff b ∈ paid p f (n+m) := by
  unfold paid at hg
  induction hg using AddSubgroup.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg, MvPolynomial.coeff_neg]
    exact neg_mem hx
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have ht : Finsupp.weight (bothCost p)
        (a.mapDomain (fun i => (false,i)) + b.mapDomain (fun i => (true,i))) ≤ n+m := by
      rw [map_add, tag_cost, tag_cost]
      exact Nat.add_le_add ha hb
    rw [repeat_shift, Iterated.charge_exact p f _ _ ht]
    apply sum_mem
    intro i hi
    rw [mul_comm, ← zsmul_eq_mul]
    apply AddSubgroup.zsmul_mem
    exact AddSubgroup.subset_closure ⟨i, (Finset.mem_filter.mp hi).2.1, rfl⟩

private theorem paid_mul {n d e : ℕ}
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ d)
    {g : PairSlots k 21} (hg : g ∈ paid p f n)
    (u : PairSlots k 21) (hu : (pairScale k 21 p u).natDegree ≤ e) :
    u * g ∈ bounded (pairScale k 21 p) (charged p f n) (e+d) := by
  unfold paid at hg
  induction hg using AddSubgroup.closure_induction generalizing u with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem (hx u hu) (hy u hu)
  | neg x _ hx =>
    rw [_root_.mul_neg u x, ← _root_.neg_mul u x]
    exact hx (-u) (by simpa using hu)
  | mem x hx =>
    apply AddSubmonoid.subset_closure
    refine ⟨x, hx, u, rfl, Nat.add_le_add hu ?_⟩
    obtain ⟨a, _, rfl⟩ := hx
    exact (pair_degree k 21 p f d hdeg a).trans (Nat.sub_le _ _)

/-- Replace every paid row by actual derivatives. The extra d covers
    each derivative separately even if high-degree terms canceled in a row. -/
theorem paid_bounded {s : Set (PairSlots k 21)} {n d e : ℕ}
    (hs : ∀ g ∈ s, g ∈ paid p f n)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ d)
    {Q : PairSlots k 21} (hQ : Q ∈ bounded (pairScale k 21 p) s e) :
    Q ∈ bounded (pairScale k 21 p) (charged p f n) (e+d) := by
  apply AddSubmonoid.closure_le.mpr _ hQ
  rintro _ ⟨g, hg, u, rfl, hu⟩
  exact paid_mul p f hdeg (hs g hg) u ((Nat.le_add_right _ _).trans hu)

#print axioms paid_shift
#print axioms paid_bounded
end
end Buchi.S9
