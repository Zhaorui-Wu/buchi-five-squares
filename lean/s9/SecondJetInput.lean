import FirstFinite

open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    (p : ℕ) [Fact p.Prime]

/-- The list U of §9.3, now in the coordinates used by WittRows. The
    indices retain the orders of the two operations on the actual (9.3)
    polynomial; τ is only multiplicative modulo the truncation. -/
structure SecondJetInput (x v : E) (G : (Slots k 21)[X]) (J : Type) where
  T : J → MvPolynomial (Fin 21) E
  hT : Ideal.span (Set.range T) = ⊤
  τ : MvPolynomial Vert E → (MvPolynomial Vert E)[X]
  h0 : ∀ f, (τ f).coeff 0 = f
  ha : ∀ f g, X^(p^21) ∣ τ (f+g) - (τ f + τ g)
  hm : ∀ f g, X^(p^21) ∣ τ (f*g) - τ f * τ g
  hx : X^(p^21) ∣ τ (MvPolynomial.C x) - (C (MvPolynomial.C x) + X)
  hv : X^(p^21) ∣ τ (MvPolynomial.C v) - C (MvPolynomial.C v)
  hY : ∀ i, X^(p^21) ∣ τ (MvPolynomial.X i) - moved p x i
  I : J → Vert →₀ ℕ
  j : J → ℕ
  hI : ∀ i, Finsupp.weight (slotWeight p) (I i) ≤ 41 * p^21
  hj : ∀ i, j i < p^21
  jet : ∀ i, T i = MvPolynomial.rename vertIndex.symm
    ((τ (D p E (I i) (curveValue (aeval (R := k) x).toRingHom v
      (G.map (toVert k))))).coeff (j i))

variable {p} {x v : E} {G : (Slots k 21)[X]}

theorem FiniteJets.second_input
    (h : FiniteJets p x v (curveValue (aeval (R := k) x).toRingHom v
      (G.map (toVert k)))) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (SecondJetInput p x v G J) := by
  classical
  obtain ⟨τ,h0,ha,hm,hx,hv,hY,U,hU,hu⟩ := h
  choose I hI j hj he using fun i : ↥U => hu i i.property
  let φ := (MvPolynomial.rename (R := E) vertIndex.symm).toRingHom
  let T : ↥U → MvPolynomial (Fin 21) E := fun i => φ i.val
  have hr : Set.range T = φ '' (↑U : Set (MvPolynomial Vert E)) := by
    ext z
    exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩, fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩
  have hT : Ideal.span (Set.range T) = ⊤ := by
    rw [hr, ← Ideal.map_span, hU, Ideal.map_top]
  exact ⟨↥U,inferInstance,⟨⟨T,hT,τ,h0,ha,hm,hx,hv,hY,I,j,hI,hj,
    fun i => congrArg φ (he i)⟩⟩⟩

/-- The generic point and the list are obtained together: no new
    hypothesis on the second determinant's coefficient field or ideal. -/
theorem CurveJets.second_input {c : k[X][X]} (h : CurveJets p c G) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : CharP E p) (x v : E),
      (∀ f : k[X][X], eval₂RingHom (aeval x).toRingHom v f = 0 ↔
        curveStar (p^21) c ∣ f) ∧
      IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set E))
        ({v} : Set E) = ⊤ ∧
      ∃ (J : Type) (_ : Fintype J), Nonempty (SecondJetInput p x v G J) := by
  obtain ⟨L,_,_,_,x,v,hker,hg,_,_,hfin⟩ := h
  exact ⟨L,inferInstance,inferInstance,inferInstance,x,v,hker,hg,hfin.second_input⟩

#print axioms CurveJets.second_input
end
end Buchi.S9
