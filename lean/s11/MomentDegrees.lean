import MomentRows

open Polynomial
namespace Buchi.S11

variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {R P D : ℕ}

/-- Only the given moments with indices from 0 through 2D occur. -/
theorem momentRow_degree (σ : S →+* S[X]) (lam : Fin (D+1) → k)
    (V : ℕ → S) (r : Fin (D+1))
    (hσ : ∀ a : k, (σ (algebraMap k S a)).natDegree = 0)
    (dV : ∀ j ≤ 2*D, (σ (V j)).natDegree ≤ P) :
    (σ (momentRow lam V r.val)).natDegree ≤ P := by
  rw [momentRow, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [map_mul]
  exact natDegree_mul_le.trans (by rw [hσ, zero_add]; exact dV _ (by omega))

theorem momentBase_degree (σ : S →+* S[X]) (U Y : S) (r : Fin (D+1))
    (hD : D+1 ≤ R) (dU : (σ U).natDegree ≤ P) (dY : (σ Y).natDegree ≤ P) :
    (σ (U * Y ^ r.val)).natDegree ≤ R*P := by
  rw [map_mul, map_pow]
  calc
    _ ≤ P + r.val*P := natDegree_mul_le_of_le dU (natDegree_pow_le_of_le _ dY)
    _ = (r.val+1)*P := by rw [Nat.succ_mul, add_comm]
    _ ≤ R*P := Nat.mul_le_mul_right _ (by omega)

theorem momentProd_degree (σ : S →+* S[X]) (U Y A : S) (r : Fin (D+1))
    (hD : D+1 ≤ R) (dU : (σ U).natDegree ≤ P) (dY : (σ Y).natDegree ≤ P)
    (dA : (σ A).natDegree ≤ R*P) :
    (σ (U * Y ^ r.val * A)).natDegree ≤ 2*R*P := by
  rw [map_mul, mul_assoc 2, two_mul]
  exact natDegree_mul_le_of_le (momentBase_degree σ U Y r hD dU dY) dA

/-- Degree budgets for the unexpanded moment row, the curve multiplier,
    the shifted-divisor multiplier and its product term, respectively. -/
theorem moment_degrees (σ : S →+* S[X]) (lam : Fin (D+1) → k)
    (V W : ℕ → S) (U Y A : S) (r : Fin (D+1)) (hR : 2 ≤ R) (hD : D+1 ≤ R)
    (hσ : ∀ a : k, (σ (algebraMap k S a)).natDegree = 0)
    (dV : ∀ j ≤ 2*D, (σ (V j)).natDegree ≤ P)
    (dW : ∀ j ≤ 2*D, (σ (W j)).natDegree ≤ P)
    (dU : (σ U).natDegree ≤ P) (dY : (σ Y).natDegree ≤ P)
    (dA : (σ A).natDegree ≤ R*P) :
    (σ (momentRow lam V r.val)).natDegree ≤ P ∧
    (σ (U * Y ^ r.val)).natDegree ≤ R*P ∧
    (σ (momentRow lam W r.val - U * Y ^ r.val * A)).natDegree ≤ 2*R*P ∧
    (σ (U * Y ^ r.val * A)).natDegree ≤ 2*R*P := by
  have hprod := momentProd_degree σ U Y A r hD dU dY dA
  refine ⟨momentRow_degree σ lam V r hσ dV, momentBase_degree σ U Y r hD dU dY, ?_, hprod⟩
  rw [map_sub]
  exact (natDegree_sub_le _ _).trans
    (max_le ((momentRow_degree σ lam W r hσ dW).trans (Nat.le_mul_of_pos_left _ (by omega))) hprod)

#print axioms moment_degrees
end Buchi.S11
