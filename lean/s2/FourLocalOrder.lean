import FourSignProjection
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

open PowerSeries
namespace Buchi.S2

/-- Local representatives of the six sections in a trivialization on
    the completed normalization of a geometric branch. -/
structure FourBranch (K : Type) [Field K] [CharZero K] where
  w : K⟦X⟧
  y : Fin 5 → K⟦X⟧
  u : K⟦X⟧
  v : K⟦X⟧
  eqn : ∀ i, y i ^ 2 = u + i.val*v + (i.val : K⟦X⟧)^2*w^2
  free : w.constantCoeff ≠ 0 ∨ ∃ i, (y i).constantCoeff ≠ 0
  nonlinear : ¬ ∃ b : K⟦X⟧, ∀ i, y i ^ 2 = (b + i.val*w)^2

namespace FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

abbrev Mark := Fin 5 × Bool

def root (a : Mark) : K⟦X⟧ :=
  (if a.2 then -P.y a.1 else P.y a.1) - a.1.val * P.w

def defect (a : Mark) : K⟦X⟧ := 2 * P.root a * P.w - P.v

theorem root_sq (a : Mark) :
    (P.root a + a.1.val * P.w)^2 = P.y a.1 ^ 2 := by
  unfold root
  rw [sub_add_cancel]
  split <;> simp

theorem residual (a : Mark) (j : Fin 5) :
    (P.root a + j.val * P.w)^2 - P.y j ^ 2 =
      (j.val - (a.1.val : K⟦X⟧)) * P.defect a := by
  unfold defect
  rw [P.eqn]
  have h := P.root_sq a
  rw [P.eqn] at h
  linear_combination h

theorem defect_ne (a : Mark) : P.defect a ≠ 0 := by
  intro h
  apply P.nonlinear
  refine ⟨P.root a, fun j => ?_⟩
  exact (sub_eq_zero.mp (by rw [P.residual,h,mul_zero])).symm

theorem product (a : Mark) (j : Fin 5) :
    (P.root (j,false)-P.root a)*(P.root (j,true)-P.root a) =
      (j.val - (a.1.val : K⟦X⟧)) * P.defect a := by
  rw [← P.residual]
  simp only [root, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem index_order {i j : Fin 5} (hn : i ≠ j) :
    order ((j.val : K⟦X⟧) - (i.val : K⟦X⟧)) = 0 := by
  by_contra h
  have he := order_ne_zero_iff_constCoeff_eq_zero.mp h
  rw [map_sub,map_natCast,map_natCast] at he
  exact hn (Fin.ext (Nat.cast_injective (R := K) (sub_eq_zero.mp he).symm))

def dist (a b : Mark) : ℕ := (P.root b-P.root a).order.toNat
def budget (a : Mark) : ℕ := (P.defect a).order.toNat

theorem total (a : Mark) (j : Fin 5) (hj : a.1 ≠ j) :
    P.dist a (j,false) + P.dist a (j,true) = P.budget a := by
  have h := congrArg PowerSeries.order (P.product a j)
  rw [order_mul,order_mul,index_order (K := K) hj,zero_add] at h
  have hn := order_eq_top.not.mpr (P.defect_ne a)
  have h₀ : (P.root (j,false)-P.root a).order ≠ ⊤ := by
    intro hz
    exact hn (by rw [← h,hz,top_add])
  have h₁ : (P.root (j,true)-P.root a).order ≠ ⊤ := by
    intro hz
    exact hn (by rw [← h,hz,add_top])
  unfold dist budget
  rw [← ENat.toNat_add h₀ h₁,h]

#print axioms total
end
end FourBranch
end Buchi.S2
