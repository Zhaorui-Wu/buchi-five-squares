import FourBranchBoundary

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def Van (f : K⟦X⟧) (n : ℕ) : Prop := (n : ℕ∞) ≤ f.order

namespace Van
variable {f g : K⟦X⟧} {n m : ℕ}

theorem zero (f : K⟦X⟧) : Van f 0 := by simp [Van]
theorem weaken (h : Van f n) (hm : m ≤ n) : Van f m :=
  le_trans (by exact_mod_cast hm : (m:ℕ∞) ≤ n) h
theorem add (hf : Van f n) (hg : Van g n) : Van (f+g) n :=
  (le_min hf hg).trans (min_order_le_order_add _ _)
theorem neg (hf : Van f n) : Van (-f) n := by simpa [Van] using hf
theorem sub (hf : Van f n) (hg : Van g n) : Van (f-g) n := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
theorem mul (hf : Van f n) (hg : Van g m) : Van (f*g) (n+m) := by
  rw [Van,order_mul,Nat.cast_add]
  exact add_le_add hf hg
theorem left (hf : Van f n) (g : K⟦X⟧) : Van (g*f) n := by
  simpa using (zero g).mul hf
theorem right (hf : Van f n) (g : K⟦X⟧) : Van (f*g) n := by
  rw [mul_comm]
  exact hf.left _
theorem cancel (h : Van (f*g) n) (hf : f.constantCoeff ≠ 0) : Van g n := by
  have he : f.order = 0 := by
    by_contra hne
    exact hf (order_ne_zero_iff_constCoeff_eq_zero.mp hne)
  rwa [Van,order_mul,he,zero_add] at h
end Van

variable (P : FourBranch K)

def delta (a b : Mark) : K⟦X⟧ := P.root b - P.root a
def val (a : Mark) : K⟦X⟧ := P.root a + a.1.val*P.w
def stepR (a b : Mark) : K⟦X⟧ := (b.1.val : K⟦X⟧)-a.1.val

theorem opp_val (a : Mark) : P.val (opp a) = -P.val a := by
  obtain ⟨i,s⟩ := a
  cases s <;> simp [opp,val,root]

theorem opp_delta (a b : Mark) :
    P.delta (opp a) b = P.delta a b + 2*P.val a := by
  have he := P.opp_val a
  unfold val at he
  change P.root (opp a) + a.1.val*P.w = _ at he
  unfold delta val
  linear_combination -he

theorem opp_both (a b : Mark) :
    P.delta (opp a) (opp b) = -(P.delta a b+2*stepR a b*P.w) := by
  have he := P.opp_val a
  have hf := P.opp_val b
  unfold val at he hf
  change P.root (opp a) + a.1.val*P.w = _ at he
  change P.root (opp b) + b.1.val*P.w = _ at hf
  unfold delta stepR
  linear_combination hf-he

theorem van_delta (a b : Mark) (hn : a.1 ≠ b.1) : Van (P.delta a b) (P.dist a b) := by
  rw [Van,P.ord_dist a b hn]
  exact le_rfl

theorem common (a b : Mark) :
    2*P.val a * P.delta a b + P.delta a b * (P.delta a b+2*stepR a b*P.w) =
      -stepR a b * P.defect a := by
  have he := P.residual a b.1
  have hq := P.root_sq b
  unfold delta val stepR
  linear_combination hq - he

def cross (a b c : Mark) : K⟦X⟧ :=
  stepR a b * P.delta a c - stepR a c * P.delta a b

theorem van_cross (a b c : Mark) (ha : (P.val a).constantCoeff ≠ 0)
    (h n : ℕ) (hb : Van (P.delta a b) h) (hc : Van (P.delta a c) h)
    (hb' : Van (P.delta (opp a) (opp b)) n) (hc' : Van (P.delta (opp a) (opp c)) n) :
    Van (P.cross a b c) (h+n) := by
  have he : 2 * P.val a * P.cross a b c =
      stepR a b*(P.delta a c*P.delta (opp a) (opp c)) -
      stepR a c*(P.delta a b*P.delta (opp a) (opp b)) := by
    rw [P.opp_both,P.opp_both,cross]
    linear_combination stepR a b * P.common a c - stepR a c * P.common a b
  have hh := ((hc.mul hc').left (stepR a b)).sub ((hb.mul hb').left (stepR a c))
  rw [← he] at hh
  exact hh.cancel (by rw [map_mul,map_ofNat]; exact mul_ne_zero (by norm_num) ha)

#print axioms van_cross
end
end Buchi.S2.FourBranch
