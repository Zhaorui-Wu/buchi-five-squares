import SecondData
import ScaledRows
import SecondEvaluate
import ScaledVertical
import IndependentScale

open scoped Polynomial
open MvPolynomial
namespace Buchi.S9
noncomputable section
variable {k E J D L K W : Type} [Field k] [Field E] [Algebra k E]
    [Field D] [Field L] [Field K] [Field W]
    (p : ℕ) [Fact p.Prime]

theorem scale_specialize (x v : E) (g : E →+* W) (t : W) (ht : t ≠ 0)
    (z u : Fin 21 → W) (f : (Slots k 21)[X]) (Q : MvPolynomial (Fin 21) (SecondSlots k))
    (hq : ∀ b ∈ Q.support, ∀ i ∈ (Q.coeff b).support,
      Finsupp.weight (secondWeight p) i + Finsupp.weight (rawSide p) b = secondE*p^21)
    (hflat : ∀ b, flattenSecond k (Q.coeff b) = secondVertical p (incVert b) f)
    (ψ : SecondSlots k →+* W)
    (hc : ∀ r, ψ (C r) = g (algebraMap k E r))
    (hz : ψ (X none) = t)
    (hv : ψ (X (some none)) = t^(p^21) * g v)
    (hx : ψ (X (some (some none))) = t * g x)
    (hZ : ∀ i, ψ (X (some (some (some i)))) = z i) :
    eval₂Hom ψ u Q = t^(secondE*p^21) * eval₂Hom g (scaleY p t⁻¹ (addY p z u))
      (curveValue (Polynomial.aeval (R := k) x).toRingHom v f) := by
  let η := (eval₂Hom g (scaleY p t⁻¹ z)).comp
    ((curveValue (Polynomial.aeval (R := k) x).toRingHom v).comp (flattenSecond k))
  have he (r) : ψ (C r) = η (C r) := by
    simp [hc,η,flattenSecond,curveValue]
  have hw (i) : ψ (X i) = t ^ secondWeight p i * η (X i) := by
    rcases i with _|(_|(_|j))
    · simp [hz,secondWeight,η,flattenSecond]
    · simp [hv,secondWeight,η,flattenSecond,curveValue]
    · simp [hx,secondWeight,η,flattenSecond,curveValue]
    · simp [hZ,secondWeight,η,flattenSecond,curveValue,scaleY,rawSide,ht]
  rw [scaled_rows p t ht Q hq ψ η he hw, ← addY_scale]
  exact congrArg (t^(secondE*p^21) * ·)
    (second_eval p x v g (scaleY p t⁻¹ z) (scaleY p t⁻¹ u) f Q hflat)

#print axioms scale_specialize
end
end Buchi.S9
