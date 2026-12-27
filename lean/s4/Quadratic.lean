import P.SmallPlaneModels.DifferentialsAndResidues.KGcMapComap
open AlgebraicFunctionFields.V Module
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] [Field E] [Algebra k E] [submoduleInProof_4 k E]
  (m : EncPrimrecCondition k F k E)

theorem stable (D : Dv k F) (τ : E ≃ₐ[k] E) (fix : ∀ a, τ (m.φ a) = m.φ a)
    {z : E} (hz : z ∈ pImpl (m.pull D)) : τ z ∈ pImpl (m.pull D) := by
  intro Q
  let R : valuationSubringInProof k E :=
    ⟨Q.1.comap τ.toRingEquiv.toRingHom, Q.2.1.comp τ.surjective,
      fun c hc => by change Q.1 (τ (algebraMap k E c)) = 1; rw [τ.commutes]; exact Q.2.2 c hc⟩
  have hp : m.finrankBound R = m.finrankBound Q := by
    apply m.isLocalRingIffValuation_2
    intro f h
    change Q.1 (τ (m.φ f)) ≤ 1
    rw [fix]
    exact (overFinrankBound m Q f).2 h
  have he : m.e R = m.e Q := by
    unfold EncPrimrecCondition.e
    rw [hp]
    change -WithZero.log (Q.1 (τ (m.φ (m.finrankBound Q).u))) = _
    rw [fix]
    rfl
  have heq : m.pull D R = m.pull D Q := by rw [m.pullEqPow, m.pullEqPow, he, hp]
  have hz' := hz R
  change R.1 z ≤ WithZero.exp (m.pull D R) at hz'
  rw [heq] at hz'
  exact hz'

theorem oddPart (D H : Dv k F) (u : E) (f : F) (hu : u ≠ 0)
    (hs : u*u = m.φ f)
    (floor : ∀ P : valuationSubringInProof k F, H P = P.valuationIdentity f / 2)
    (b : F) : u * m.φ b ∈ pImpl (m.pull D) ↔ b ∈ pImpl (D+H) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have uval (Q : valuationSubringInProof k E) :
      Q.valuationIdentity u + Q.valuationIdentity u =
      m.e Q * (m.finrankBound Q).valuationIdentity f := by
    rw [← Q.orderIdentity_2 hu hu, hs, m.valuationIdentityEqComapDistinct]
  have hb' := (map_ne_zero m.φ).2 hb
  rw [valuationIdentityIff_3 (mul_ne_zero hu hb'), valuationIdentityIff_3 hb,
    m.surjectiveFinrankBound_2.forall]
  apply forall_congr'
  intro Q
  rw [m.pullEqPow, Q.orderIdentity_2 hu hb', m.valuationIdentityEqComapDistinct,
    Finsupp.add_apply, floor]
  have key : - (m.e Q * D (m.finrankBound Q)) ≤ Q.valuationIdentity u +
      m.e Q * (m.finrankBound Q).valuationIdentity b ↔
      -(2 * D (m.finrankBound Q)) ≤ (m.finrankBound Q).valuationIdentity f +
        2 * (m.finrankBound Q).valuationIdentity b := by
    conv_rhs => rw [← mul_le_mul_iff_right₀ (m.valuePos Q)]
    constructor <;> intro h <;> linarith [uval Q]
  rw [key]
  omega

#print axioms oddPart
end Buchi.S4
