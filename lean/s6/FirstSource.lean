import FirstCols
import FirstRows
import ContactAffine

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Lattice

namespace Buchi.S6
noncomputable section

variable (p : ℕ) [Fact p.Prime]
abbrev LowTag := ↥(lowBlocks p)
local notation "B" => LowTag p

def firstWidth (i : Fin 5) (b : B) : ℕ :=
  min (firstCap p b) (∑ j, fourOrders i 0 (firstPrior p b) j)

theorem first_blank (b : B) : blank b.val.1 :=
  ((mem_arrays p _).mp (Finset.mem_sigma.mp b.property).1).2

/-- The source columns selected by the finite Taylor minor fit in the
original space. A group with no rows contributes no columns, even in
the case of a negative real upper endpoint for the last exponent. -/
theorem first_allowed (i : Fin 5) (b : B) (r : ℕ) (hr : r < firstWidth p i b) :
    fill b.val.1 b.val.2 r ∈ contactSet p := by
  obtain ⟨ha,hu⟩ := Finset.mem_sigma.mp b.property
  have hu' := Finset.mem_range.mp hu
  rw [firstWidth, fourOrders_sum, lt_min_iff, mul_zero, zero_add] at hr
  have hY : 0 < firstPrior p b := Nat.pos_of_ne_zero fun hz => by
    have h := hr.2
    rw [hz, mul_zero] at h
    exact Nat.not_lt_zero _ h
  unfold firstPrior at hY
  have hx := Nat.lt_ceil.mp hu'
  have hy := Nat.lt_ceil.mp hY
  have hnn : 0 ≤ (54 - X p b.val.1 - Y p b.val.1) * mesh p - b.val.2 := by
    push_cast at hy
    linarith only [hx, hy, mesh_pos p]
  refine ((low_fill p _ (first_blank p b) _ _).mpr ⟨ha, hu', ?_⟩).1
  rw [closedCount, ite_eq_left hnn]
  exact hr.1

theorem first_allowed_row (b : B) (r : ℕ) (hr : r < firstPrior p b) :
    Finsupp.weight (xWeight p) (fill b.val.1 b.val.2 r) < lowOrder p ∧
    Finsupp.weight (yWeight p) (fill b.val.1 b.val.2 r) < lowOrder p := by
  have hu := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_sigma.mp b.property).2)
  unfold firstPrior at hr
  have hv := Nat.lt_ceil.mp hr
  rw [sub_mul, X, div_mul_cancel₀ _ (mesh_pos p).ne'] at hu
  rw [sub_mul, Y, div_mul_cancel₀ _ (mesh_pos p).ne'] at hv
  rw [x_fill, y_fill, lowOrder, low_threshold, low_threshold, Nat.cast_add, Nat.cast_add]
  exact ⟨by linarith only [hu], by linarith only [hv]⟩

variable (k : Type) [Field k] [CharP k p]
local notation "Poly" => MvPolynomial XY k
local notation "W" => WittVector p Poly

/-- A low chart has a left inverse on the full polynomial ring. As it
preserves the finite-dimensional contact space, it is bijective there. -/
def lowEquiv (i : Fin 5) : contactSpace k p ≃ₗ[k] contactSpace k p := by
  let L := (lowChange k p i).toLinearMap.restrict (lowChange_mem k p i)
  let U := planeWitt k p 0
  let V := planeWitt k p 1
  let t : W := i.val
  let E := chartEval k p (U + t^2 + t*V) V
  have he : E.comp (lowChange k p i) = AlgHom.id k Poly := by
    rw [show E = chartEval k p (U + t^2 + t*V) V by rfl, chart_low]
    change chartEval k p (U + t^2 + t*V - t*V - t^2) V = _
    rw [add_sub_cancel_right, add_sub_cancel_right, ← lowChange_zero k p]
    simp [lowChange, markSubst, chartEval, U, V]
  have hi : Function.Injective L := by
    intro f g h
    have h' := congrArg E (congrArg Subtype.val h)
    change (E.comp (lowChange k p i)) f.val = (E.comp (lowChange k p i)) g.val at h'
    rw [he] at h'
    exact Subtype.ext h'
  exact LinearEquiv.ofBijective L ⟨hi, LinearMap.surjective_of_injective hi⟩

/-- Select whole blocks in the i-th low chart, then pull them back to
the original coordinate system. -/
def firstSource (i : Fin 5) :
    (∀ b, Fin (firstWidth p i b) → k) →ₗ[k] contactSpace k p :=
  (lowEquiv p k i).symm.toLinearMap.comp
    ((blockLin k B (fun b => b.val.1) (fun b => b.val.2) (firstWidth p i)).codRestrict
      (contactSpace k p) (blockLin_mem k B (fun b => b.val.1) (fun b => b.val.2) (firstWidth p i)
        (contactSet p) (first_allowed p i)))

theorem firstSource_chart (i : Fin 5) (f : ∀ b, Fin (firstWidth p i b) → k) :
    lowChange k p i (firstSource p k i f).val =
      blockLin k B (fun b => b.val.1) (fun b => b.val.2) (firstWidth p i) f := by
  let y : contactSpace k p :=
    ⟨blockLin k B (fun b => b.val.1) (fun b => b.val.2) (firstWidth p i) f,
      blockLin_mem k B (fun b => b.val.1) (fun b => b.val.2) (firstWidth p i)
        (contactSet p) (first_allowed p i) f⟩
  exact congrArg Subtype.val ((lowEquiv p k i).apply_symm_apply y)

end
end Buchi.S6
