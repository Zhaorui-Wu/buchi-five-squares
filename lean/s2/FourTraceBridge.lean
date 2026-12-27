import FourTraceSum

namespace Buchi.S2

variable {L : Type} [Field L] [CharZero L] [DecidableEq L]

theorem four_reverse_of_sum (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (a u v b B : L) (hB : B ≠ 0)
    (hu : u^2 = a^2+B) (hv : v^2 = a^2+2*B) (hb : b^2 = a^2+3*B)
    (hs : TraceSum τ (2*(a/b)^2) (6*a*u*v/b^3)) :
    τ (a^2/B) = a^2/B ∨ τ (a^2/B) = -3-a^2/B := by
  apply four_reverse τ hτ fix a u v b B hB hu hv hb
  rintro _ _ rfl rfl hne hc
  exact secant_of_sum _ _ _ hne hc hs

/-- Apply the secant argument to both consecutive quartets. Their two
    possible nontrivial reflections differ by a translation by two. -/
theorem four_trace_alternatives (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (A B : L) (hB : B ≠ 0) (y : Fin 5 → L)
    (hy : ∀ i, y i ^ 2 = A + i.val*B)
    (hs₃ : TraceSum τ (2*(y 0/y 3)^2) (6*y 0*y 1*y 2/(y 3)^3))
    (hs₅ : TraceSum τ (2*(y 1/y 4)^2) (6*y 1*y 2*y 3/(y 4)^3)) :
    (τ (A/B) = A/B ∨ τ (A/B) = -3-A/B) ∧
    (τ (A/B) = A/B ∨ τ (A/B) = -5-A/B) := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have h4 := hy 4
  norm_num at h0 h1 h2 h3 h4
  constructor
  · rw [← h0]
    exact four_reverse_of_sum τ hτ fix _ _ _ _ _ hB (by rw [h0,h1])
      (by rw [h0,h2]) (by rw [h0,h3]) hs₃
  · have h := four_reverse_of_sum τ hτ fix (y 1) (y 2) (y 3) (y 4) B hB
      (by rw [h1,h2]; ring) (by rw [h1,h3]; ring) (by rw [h1,h4]; ring) hs₅
    rw [h1,add_div,div_self hB,map_add,map_one] at h
    rcases h with h | h
    · exact .inl (add_right_cancel h)
    · right
      linear_combination h

theorem four_trace_complete (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (A B : L) (hB : B ≠ 0) (y : Fin 5 → L)
    (hy : ∀ i, y i ^ 2 = A + i.val*B)
    (hs₃ : TraceSum τ (2*(y 0/y 3)^2) (6*y 0*y 1*y 2/(y 3)^3))
    (hs₅ : TraceSum τ (2*(y 1/y 4)^2) (6*y 1*y 2*y 3/(y 4)^3))
    (hr : ∀ t : ℚ, (t:L) = A/B → (∀ i, y i ≠ 0) → ∀ p : Fin 5,
      (∀ i j, i ≠ p → j ≠ p → ∃ q : ℚ, y i = q*y j) → BoundaryRelation p t) :
    False := by
  obtain ⟨h₃,h₅⟩ := four_trace_alternatives τ hτ fix A B hB y hy hs₃ hs₅
  exact four_trace_group τ fix A B hB y hy h₃ h₅ hr

#print axioms four_trace_complete
end Buchi.S2
