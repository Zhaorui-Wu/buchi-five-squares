import FourRelation
import FourTrace

namespace Buchi.S2

private theorem boundary_nonneg (p : Fin 5) (t : ℚ)
    (h : ∀ i j : Fin 5, i ≠ p → j ≠ p → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) :
    0 ≤ (boundaryX p t).num := by
  let i : Fin 5 := if p.val < 2 then 4 else 0
  let j : Fin 5 := if p = 0 then 1 else if p = 1 then 0 else if p = 4 then 3 else 4
  have hi : i ≠ p := by unfold i; fin_cases p <;> decide
  have hj : j ≠ p := by unfold j; fin_cases p <;> decide
  have he : boundaryX p t = (omitRow p).k*(t+i.val)/(t+j.val) := by
    fin_cases p <;> norm_num [boundaryX,omitRow,origin,step,FourKind.last,i,j]
    ring_nf
  obtain ⟨q,hq⟩ := h i j hi hj
  rw [Rat.num_nonneg,he,hq]
  by_cases hz : t+j.val = 0
  · simp [hz]
  rw [mul_left_comm, mul_div_cancel_left₀ _ hz]
  positivity

/-- The only remaining input is a relation of actual rational points,
    with no bound on n required for the two symmetric families. -/
def BoundaryRelation (p : Fin 5) (t : ℚ) : Prop :=
  ∃ P : (omitRow p).curve.Point, P.xRep = ![boundaryX p t, 1] ∧
    ∃ d n : ℤ, 0 < d ∧ (omitRow p = .asymmetric → |n| ≤ d) ∧
      d • P = n • (omitRow p).signPoint

theorem four_group_boundary (t : ℚ) (f : Fin 5 → Bool)
    (hs : ∀ i j, f i = f j → ∃ q : ℚ, t+i.val = (t+j.val)*q^2)
    (hr : ∀ p : Fin 5,
      (∀ i j : Fin 5, i ≠ p → j ≠ p → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) →
      BoundaryRelation p t) : False := by
  obtain ⟨p,hp⟩ := four_omit t f hs
  obtain ⟨P,hP,d,n,hd,hn,he⟩ := hr p hp
  have hc := FourKind.ofX hP (boundary_nonneg p t hp)
  exact (four_omission_gap t p hp).not_gt (hc.sign_bound d n hd hn he)

#print axioms four_group_boundary

/-- Direct interface to the trace and divisor arguments for a single
    orbit. Only the projected point relation is required, not a choice
    of roots, a square-class decomposition or a height comparison. -/
theorem four_trace_group {L : Type} [Field L] [CharZero L] (τ : L →+* L)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (A B : L) (hB : B ≠ 0) (y : Fin 5 → L)
    (hy : ∀ i, y i ^ 2 = A + i.val*B)
    (h₃ : τ (A/B) = A/B ∨ τ (A/B) = -3-A/B)
    (h₅ : τ (A/B) = A/B ∨ τ (A/B) = -5-A/B)
    (hr : ∀ t : ℚ, (t:L) = A/B → (∀ i, y i ≠ 0) → ∀ p : Fin 5,
      (∀ i j, i ≠ p → j ≠ p → ∃ q : ℚ, y i = q*y j) → BoundaryRelation p t) :
    False := by
  obtain ⟨t,ht,hy0,p,hp,hgap⟩ := four_trace_gap τ fix A B hB y hy h₃ h₅
  obtain ⟨P,hP,d,n,hd,hn,he⟩ := hr t ht hy0 p hp
  have hsq (i : Fin 5) : y i ^ 2 = B*((t:L)+i.val) := by
    rw [hy,ht,mul_add,mul_div_cancel₀ _ hB,mul_comm B]
  have hs (i j : Fin 5) (hi : i ≠ p) (hj : j ≠ p) :
      ∃ q : ℚ, t+i.val = (t+j.val)*q^2 := by
    obtain ⟨q,hq⟩ := hp i j hi hj
    refine ⟨q,Rat.cast_injective (α := L) ?_⟩
    push_cast
    apply mul_left_cancel₀ hB
    rw [← hsq,hq,mul_pow,hsq]
    ring
  have hc := FourKind.ofX hP (boundary_nonneg p t hs)
  exact hgap.not_gt (hc.sign_bound d n hd hn he)

#print axioms four_trace_group
end Buchi.S2
