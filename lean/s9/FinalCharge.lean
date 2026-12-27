import SelectShift
import PaidShift
import SecondConnect

open Polynomial Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Increments 21) k)
local notation "P₉" => p ^ 21

omit [Fact p.Prime] in
private theorem wt_weight (a : Increments 21 →₀ ℕ) :
    wt p a = Finsupp.weight (fun i : Increments 21 => cost p i.1 i.2.val) a := by
  simp [Finsupp.weight_eq_sum, wt, mul_comm]

omit [Fact p.Prime] in
theorem wt_vertical (i : Vert →₀ ℕ) :
    wt p (i.mapDomain (fun t : Vert => (false,(vertIndex.symm t).succ))) =
      3 * Finsupp.weight (slotWeight p) i := by
  rw [wt_weight,Finsupp.weight_apply,Finsupp.sum_mapDomain_index]
  · rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change i t * (3 * slotWeight p t) = 3 * (i t * slotWeight p t)
    exact Nat.mul_left_comm _ _ _
  · simp
  · simp [add_mul]

omit [Fact p.Prime] in
theorem wt_base (b : Bool) (j : ℕ) :
    wt p (Finsupp.single (b,(0 : Fin 22)) j) = 3 * j := by
  rw [wt_weight,Finsupp.weight_single]
  simp [cost,mul_comm]

theorem paid_mono {n m : ℕ} (h : n ≤ m) : paid p f n ≤ paid p f m := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hi.trans h,rfl⟩

private theorem paid_base {g : PairSlots k 21} {n : ℕ} (hg : g ∈ paid p f n)
    (b : Bool) (j : ℕ) (hj : j ≤ P₉-1) :
    (fullShift k p g).coeff (Finsupp.single (b,0) j) ∈ paid p f (n + 3*P₉) :=
  paid_shift p f hg _ ((wt_base p b j).trans_le
    (Nat.mul_le_mul_left _ (hj.trans (Nat.sub_le _ _))))

private theorem paid_vertical {g : PairSlots k 21} {n m : ℕ} (hg : g ∈ paid p f n)
    (i : Vert →₀ ℕ) (hi : Finsupp.weight (slotWeight p) i ≤ m) :
    (verticalPairShift k p g).coeff i ∈ paid p f (n + 3*m) := by
  rw [vertical_full]
  exact paid_shift p f hg _ ((wt_vertical p i).trans_le (Nat.mul_le_mul_left _ hi))

variable (z lam : ℕ) {o : Set (PairSlots k 21)}

/-- The new rows use y, vertical, x, vertical and x orders in turn:
    3 + 3·41 + 3 + 3 + 3 = 135. Old rows use only the final x order. -/
theorem post_paid (ho : ∀ g ∈ o, g ∈ paid p f (lam*P₉)) :
    ∀ g ∈ postFamily p (derived (wittShift (Slots k 21) 21 p)
      (charged p f (z*P₉)) (P₉-1)) o,
      g ∈ paid p f (max (z+135) (lam+3) * P₉) := by
  rintro _ ⟨u,hu,j,hj,rfl⟩
  rw [xPair_full]
  rcases hu with hu|hu
  · obtain ⟨t,ht,i,hi,rfl⟩ := hu
    obtain ⟨r,hr,l,hl,rfl⟩ := ht
    obtain ⟨q,hq,a,ha,rfl⟩ := hr
    obtain ⟨y,hy,b,hb,rfl⟩ := hq
    have h0 : y ∈ paid p f (z*P₉) := AddSubgroup.subset_closure hy
    rw [wittShift_full,xPair_full]
    have h1 := paid_base p f h0 true b hb
    have h2 := paid_vertical p f h1 a ha
    have h3 := paid_base p f h2 false l hl
    have h4 := paid_vertical p f h3 i hi
    have h5 := paid_base p f h4 false j hj
    refine paid_mono p f ?_ h5
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left _ _))
    exact le_of_eq (by ring)
  · have h := paid_base p f (ho u hu) false j hj
    refine paid_mono p f ?_ h
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)

theorem post_bounded (ho : ∀ g ∈ o, g ∈ paid p f (lam*P₉))
    {d e : ℕ} (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ d)
    {Q : PairSlots k 21} (hQ : Q ∈ bounded (pairScale k 21 p)
      (postFamily p (derived (wittShift (Slots k 21) 21 p)
        (charged p f (z*P₉)) (P₉-1)) o) e) :
    Q ∈ bounded (pairScale k 21 p)
      (charged p f (max (z+135) (lam+3) * P₉)) (e+d) :=
  paid_bounded p f (post_paid p f z lam ho) hdeg hQ

#print axioms post_paid
#print axioms post_bounded
end
end Buchi.S9
