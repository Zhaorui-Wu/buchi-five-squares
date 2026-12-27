import JetDiff

open Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
variable {K : Type} [Field K]

structure Box (F : K[X][X]) (ny nx : ℕ) : Prop where
  y : F.natDegree ≤ ny
  x : ∀ i, (F.coeff i).natDegree ≤ nx

namespace Box
variable {F G : K[X][X]} {n m r s : ℕ}

theorem mono (h : Box F n m) (hr : n ≤ r) (hs : m ≤ s) : Box F r s :=
  ⟨h.y.trans hr,fun i => (h.x i).trans hs⟩

theorem dx (h : Box F n m) : Box (JD.dx F) n m := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_dx, natDegree_le_iff_coeff_eq_zero.mp h.y i hi, map_zero]
  intro i
  rw [coeff_dx]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.x i))

theorem dy (h : Box F n m) : Box F.derivative n m := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.y),fun i => ?_⟩
  rw [coeff_derivative, ← Nat.cast_succ]
  apply natDegree_mul_le.trans
  rw [natDegree_natCast, add_zero]
  exact h.x _

theorem mul (h : Box F n m) (g : Box G r s) : Box (F*G) (n+r) (m+s) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.y g.y),fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun a _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h.x _) (g.x _))

theorem sub (h : Box F n m) (g : Box G n m) : Box (F-G) n m := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.y g.y),fun i => ?_⟩
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (h.x _) (g.x _))

theorem natCast (c : ℕ) : Box (c : K[X][X]) 0 0 := by
  refine ⟨by simp,fun i => ?_⟩
  rw [← map_natCast (C : K[X] →+* K[X][X]), coeff_C]
  split <;> simp

theorem pow (h : Box F n m) (k : ℕ) : Box (F^k) (k*n) (k*m) := by
  induction k with
  | zero => simpa using natCast (K := K) 1
  | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h

theorem flow (h : Box F n m) (g : Box G r s) : Box (JD.flow F G) (n+r) (m+s) :=
  (h.dy.mul g.dx).sub (h.dx.mul g.dy)

theorem U (h : Box F n m) (k : ℕ) : Box (JD.U F k) (1+2*k*n) ((1+2*k)*m) := by
  induction k with
  | zero =>
    constructor
    · simp [JD.U]
    intro i
    rw [JD.U, coeff_X]
    split <;> simp
  | succ k ih =>
    rw [JD.U]
    apply sub
    · apply (h.dy.mul (h.flow ih)).mono <;> exact le_of_eq (by ring)
    · apply (((natCast _).mul ih).mul (h.flow h.dy)).mono <;> exact le_of_eq (by ring)

theorem V (h : Box F n m) (k : ℕ) : Box (JD.V F k) (1+2*k*n) ((1+2*k)*m) := by
  apply ((natCast _).mul (h.dy.pow (2*k))).mono
  · omega
  · rw [add_mul,one_mul]; omega

end Box
end
end Buchi.S4.Window.NF.RR.JD
