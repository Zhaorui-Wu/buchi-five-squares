import RankBlocks
import LatticeCost
open Polynomial LinearMap Module
namespace Buchi.S6.Lattice
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

def centre (i j : Fin 5) : k := -(i.val:k) - (j.val:k)

omit [Fact p.Prime] in
include p in
theorem centre_inj (hp : 4 < p) (i : Fin 5) : Function.Injective (centre k i) := by
  intro j l h
  have he : (j.val:k) = l.val := sub_right_inj.mp h
  have hc {a b : ℕ} (ha : a ≤ 4) (hab : b ≤ a) (hh : (a:k) = b) : a = b := by
    have h0 : ((a-b:ℕ):k) = 0 := by rw [Nat.cast_sub hab, hh, sub_self]
    have hd := (CharP.cast_eq_zero_iff k p _).mp h0
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  apply Fin.ext
  rcases le_total j.val l.val with hm|hm
  · exact (hc (by omega) hm he.symm).symm
  · exact hc (by omega) hm he

#print axioms centre_inj
def fourOrders (i : Fin 5) (ordinary prior : ℕ) (j : Fin 4) :=
  if j.val < i.val then prior else ordinary

theorem fourOrders_sum (i : Fin 5) (a b : ℕ) :
    (∑ j : Fin 4, fourOrders i a b j) = (4-i.val)*a + i.val*b := by
  fin_cases i <;> simp [Fin.sum_univ_succ, fourOrders] <;> omega

theorem four_distinct (hp : 4 < p) (i : Fin 5) :
    Function.Injective (fun j : Fin 4 => centre k i (i.succAbove j)) :=
  (centre_inj k p hp i).comp Fin.succAbove_right_injective

variable {E : Type} [AddCommGroup E] [Module k E] {B : Type} [Fintype B]

/-- The input for a block argument consists only of an ordered map
into the rows and its diagonal action, not a rank hypothesis. -/
def TaylorMinor (R : Submodule k E) (i : Fin 5) (cap ordinary prior : B → ℕ) : Prop :=
  ∃ (_ : LinearOrder B)
    (T : (∀ b, Fin (min (cap b) (∑ j : Fin 4, fourOrders i (ordinary b) (prior b) j)) → k)
        →ₗ[k] E),
    (∀ f, T f ∈ R) ∧
    ∀ f, T f = 0 → ∀ b, (∀ a, a < b → f a = 0) →
      ∀ j : Fin 4, ∀ m < fourOrders i (ordinary b) (prior b) j,
        (taylor (centre k i (i.succAbove j))
          ((degreeLTEquiv k _).symm (f b) : k[X])).coeff m = 0

theorem TaylorMinor.bound (hp : 4 < p) (R : Submodule k E) [FiniteDimensional k R]
    (i : Fin 5) (cap ordinary prior : B → ℕ) (ht : TaylorMinor k R i cap ordinary prior) :
    (∑ b, min (cap b) ((4-i.val)*ordinary b + i.val*prior b)) ≤ finrank k R := by
  obtain ⟨ord,T,hm,hd⟩ := ht
  have h := blockRank_in R cap (fun b => fourOrders i (ordinary b) (prior b))
    (fun _ j => centre k i (i.succAbove j)) (fun _ => four_distinct k p hp i) T hm hd
  simpa only [fourOrders_sum] using h

#print axioms TaylorMinor.bound

end
end Buchi.S6.Lattice
