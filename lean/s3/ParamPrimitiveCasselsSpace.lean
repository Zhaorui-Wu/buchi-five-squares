import ParamPrimitiveCasselsMatrix

/-! A basis-independent version of the trace form small-zero bound. -/

open Matrix
namespace Buchi.S3.Param

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem traceSpaceSmall {V : Submodule ℚ (Matrix n n ℚ)}
    {M : Fin 3 → Matrix n n ℤ} {H : ℤ}
    (hn : 0 ≤ H) (hM : ∀ i r s, |M i r s| ≤ H)
    (hspan : Submodule.span ℚ (Set.range (fun i => (M i).map (Int.castRingHom ℚ))) = V)
    (hdim : Module.finrank ℚ V = 3)
    (hex : ∃ A ∈ V, A ≠ 0 ∧ Matrix.trace (A^2) = 0) :
    ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℚ) ∈ V ∧
      B.map (Int.castRingHom ℚ) ≠ 0 ∧ Matrix.trace ((B.map (Int.castRingHom ℚ))^2) = 0 ∧
      ∀ r s, |B r s| ≤ 3*(6*((Fintype.card n:ℤ)^2 * H^2 + 1))^3*H := by
  let f (i : Fin 3) := (M i).map (Int.castRingHom ℚ)
  have hlin : LinearIndependent ℚ f := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 3) = Module.finrank ℚ (Submodule.span ℚ (Set.range f))
    rw [show Submodule.span ℚ (Set.range f) = V from hspan, hdim, Fintype.card_fin]
  obtain ⟨A,hv,ha,ht⟩ := hex
  rw [← hspan] at hv
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (by simpa using hx.symm)
  obtain ⟨y,hy,hytr,_,hyb⟩ := traceTripleSmall hn hM ⟨x,hx0,by rw [hx,ht]⟩
  let B := ∑ i, y i • M i
  have hb : (∑ i, (y i:ℚ) • f i) = B.map (Int.castRingHom ℚ) := by
    ext r s
    simp only [B, f, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.coe_castRingHom]
  refine ⟨B,?_,?_,?_,hyb⟩
  · rw [← hspan]
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun i => (y i:ℚ), hb⟩
  · intro h
    have hz := Fintype.linearIndependent_iff.mp hlin (fun i => (y i:ℚ)) (hb.trans h)
    exact hy (funext fun i => Int.cast_eq_zero.mp (hz i))
  · change Matrix.trace (B^2) = 0 at hytr
    have ht' := congrArg (Int.castRingHom ℚ) hytr
    simpa [sq, Matrix.trace, Matrix.mul_apply] using ht'

#print axioms traceSpaceSmall
end Buchi.S3.Param
