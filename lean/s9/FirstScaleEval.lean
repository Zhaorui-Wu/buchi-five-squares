import FirstPoint
import FirstEvaluate
import FirstScaledRows

open scoped Polynomial
open MvPolynomial
namespace Buchi.S9

/-- Evaluate a first-box homogeneous row at the scaled generic point.
    The inverse scaling of both positive vectors passes through Witt addition. -/
theorem first_scale_eval {k E D W : Type} [Field k] [Field E] [Field D] [Field W]
    [Algebra E D] (p : ℕ) [Fact p.Prime] (r : (Slots k 21)[X] →+* E)
    (t : D) (ht : t ≠ 0) (g : D →+* W) (z u : Fin 21 → W)
    (f : MvPolynomial (Increments 21) k) (a : Increments 21 →₀ ℕ)
    (Q : MvPolynomial (Fin 21) (BoxSlots k 21))
    (hq : ∀ b ∈ Q.support, ∀ i ∈ (Q.coeff b).support,
      Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b = 44*BuchiS8.A*p^21)
    (hflat : ∀ b, flattenPair k 21 (Q.coeff b) =
      (Iterated.twice k 21 p f).coeff (Iterated.jointIndex a b)) :
    eval₂Hom ((eval₂Hom g z).comp (firstPoint p r t)) u Q =
      (g t)^(44*BuchiS8.A*p^21) * eval₂Hom g (addY p z u)
        (baseY p (algebraMap E D) t⁻¹ (MvPolynomial.map r ((pairShift k 21 p f).coeff a))) := by
  let ψ := (eval₂Hom g z).comp (firstPoint p r t)
  let β := g.comp (algebraMap E D)
  let η := (eval₂Hom (β.comp r) (scaleY p (g t)⁻¹ z)).comp (flattenPair k 21)
  have ht' : g t ≠ 0 := (map_ne_zero_iff g g.injective).mpr ht
  have he (b) : ψ (C b) = η (C b) := by
    simp [ψ,η,β,firstPoint,firstGround,flattenPair,pairC]
  have hw (i) : ψ (X i) = (g t) ^ hWeight p i * η (X i) := by
    rcases i with _|⟨b,j⟩
    · simp [ψ,η,firstPoint,flattenPair,hWeight]
    cases b with
    | false => simp [ψ,η,β,firstPoint,flattenPair,hWeight,rawWt,originSlot]
    | true =>
      cases j using Fin.cases with
      | zero => simp [ψ,η,β,firstPoint,flattenPair,hWeight,rawWt,originSlot,coords]
      | succ j =>
        simp [ψ,η,firstPoint,flattenPair,hWeight,rawWt,originSlot,coords,scaleY,rawSide,ht']
  rw [first_scaled_rows p (g t) ht' Q hq ψ η he hw,eval_baseY,map_inv₀,
    eval₂Hom_map_hom,← addY_scale]
  exact congrArg ((g t)^(44*BuchiS8.A*p^21) * ·)
    (first_eval p r β (scaleY p (g t)⁻¹ z) (scaleY p (g t)⁻¹ u) f a Q hflat)

#print axioms first_scale_eval
end Buchi.S9
