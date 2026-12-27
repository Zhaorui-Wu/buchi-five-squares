import FirstSource
import TriOrder

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S6.Lattice
open Polynomial

namespace Buchi.S6
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "B" => LowTag p
local notation "Tag" => (Σ _ : XY →₀ ℕ, ℕ)
local notation "Poly" => MvPolynomial XY k

/-- Read an allowed doubly-low coefficient in the range of the true
map, but compute it from the block columns in the i-th mark chart. -/
theorem first_row_zero (i : Fin 5) (f : ∀ b, Fin (firstWidth p i b) → k)
    (hf : LinearMap.pi (doubleRows k p i) (firstSource p k i f) = 0)
    (j : Fin 5) (hj : j < i) (b : B) (r : ℕ) (hr : r < firstPrior p b) :
    (chartEval k p (planeWitt k p 0) (pairS k p i j)
      (blockLin k B (fun z => z.val.1) (fun z => z.val.2) (firstWidth p i) f)).coeff
        (fill b.val.1 b.val.2 r) = 0 := by
  have hh := congrFun hf ⟨j,hj⟩
  change pairLow k p i j (firstSource p k i f).val = 0 at hh
  have he := congrArg (fun P : Poly => P.coeff (fill b.val.1 b.val.2 r)) hh
  change (pairLow k p i j (firstSource p k i f).val).coeff (fill b.val.1 b.val.2 r) = 0 at he
  rw [pairLow_coeff, ite_eq_left (first_allowed_row p b r hr), pairChange_left,
    AlgHom.comp_apply, firstSource_chart] at he
  exact he

/-- The Taylor-minor reduction with genuine source columns and genuine
two-mark rows. Only the triangular action of each chart remains local. -/
theorem first_rows_of_tri (i : Fin 5)
    (hoff : ∀ j : Fin 5, i ≠ j → ∀ a b : XY →₀ ℕ, blank a → blank b →
      ∀ (u v r : ℕ) (q : k[X]), @LT.lt Tag (triOrder p).toLT ⟨b,v⟩ ⟨a,u⟩ →
        (chartEval k p (planeWitt k p 0) (pairS k p i j)
          (blockPoly k a u q)).coeff (fill b v r) = 0)
    (hdiag : ∀ j : Fin 5, i ≠ j → ∀ a : XY →₀ ℕ, blank a →
      ∀ (u r : ℕ) (q : k[X]),
        (chartEval k p (planeWitt k p 0) (pairS k p i j)
          (blockPoly k a u q)).coeff (fill a u r) = 0 →
        (taylor (centre k i j) q).coeff r = 0) : FirstRows k p i := by
  let _ : LinearOrder Tag := triOrder p
  let ordB : LinearOrder B := LinearOrder.lift' (fun b : B => b.val) Subtype.val_injective
  refine ⟨ordB, (LinearMap.pi (doubleRows k p i)).comp (firstSource p k i),
    fun f => ⟨firstSource p k i f, rfl⟩, ?_⟩
  intro f hf b hb j r hr
  rw [fourOrders] at hr
  split at hr
  · next hj =>
    have hj' : j.castSucc < i := hj
    rw [Fin.succAbove_of_castSucc_lt i j hj']
    refine hdiag j.castSucc (ne_of_gt hj') b.val.1 (first_blank p b) b.val.2 r _ ?_
    let φ : Poly →ₗ[k] k := (MvPolynomial.lcoeff k (fill b.val.1 b.val.2 r)).comp
      (chartEval k p (planeWitt k p 0) (pairS k p i j.castSucc)).toLinearMap
    have hφ := blockLin_diag k B (fun z => z.val.1) (fun z => z.val.2) (firstWidth p i)
      f b hb φ (fun c hc q => hoff j.castSucc (ne_of_gt hj') c.val.1 b.val.1
        (first_blank p c) (first_blank p b) c.val.2 b.val.2 r q hc)
    exact hφ.symm.trans (first_row_zero k p i f hf _ hj' b r hr)
  · exact False.elim (Nat.not_lt_zero _ hr)

end
end Buchi.S6
