import MixOnChart

open scoped Polynomial
open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {k E D K L J : Type} [Field k] [Field E] [Field D] [Field L] [Field K]
  [Algebra k E] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
  [Algebra k K] [Algebra D L] [Algebra k L] [IsScalarTower k D L]
  {p : ℕ} [Fact p.Prime] [Fintype J] {c : k[X][X]} {f : J → (Slots k 21)[X]}

variable {x v : E} {t : D} {ι : K →ₐ[k] L} {φ : SecondSlots K →+* MvPolynomial (Fin 21) L}
variable [Infinite K] [Infinite L] [CharP K p] [PerfectRing K p]
    {G : (Slots k 21)[X]} {jets : SecondJetInput p x v G J}

set_option maxHeartbeats 800000 in
theorem OnChart.present (h : OnChart p x v t ι φ) (ht : t ≠ 0)
    (a : SecondData p c jets.lift) (N : Option (Fin 21) × J → K)
    (hN : AlgebraicIndependent D (fun i => ι (N i)))
    (ch : Reduction.System.Chart (MvPolynomial.map (algebraMap k K) a.H) secondRetained φ) :
    Nonempty (SecondPresentation p c jets) := by
  let I := Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (a.low i)))
  have hlow (j : J) (b : Fin 21 →₀ ℕ) (hb : Finsupp.weight (rawSide p) b ≤ p^21) :
      MvPolynomial.map (algebraMap k K) ((a.Q j).coeff b) ∈ I :=
    Ideal.subset_span ⟨(j,⟨b,hb⟩),rfl⟩
  have hp := (Fact.out : p.Prime).pos
  let s := mixSystem p a.Q N hp a.hq hlow
  have hn (i : Option (Fin 21) × J) : rowUnit p t i.1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht)
  refine ⟨⟨SecondLow p J,a.H,a.d,a.low,_,a.hH,a.hd,a.hF,a.ht,a.hdR,a.low_grade,?_,
    ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,s,
      Fin 21,L,D,inferInstance,inferInstance,inferInstance,inferInstance,
      baseY p (algebraMap E D) t⁻¹,φ,_,id,ch,independent_scale hN _ hn,?_⟩⟩⟩
  · intro i
    exact ⟨i.1,incVert i.2.val,by rw [incVert_weight]; exact i.2.property,a.hflat _ _⟩
  · apply Reduction.System.shiftBox_wittRows
    intro W _ g z u l
    exact h.evaluate ht a N g z u l

#print axioms OnChart.present
end
end Buchi.S9
