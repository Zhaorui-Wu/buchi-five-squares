import DehomBound06

open BuchiS8 MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- Combine the §6 degree and energy bounds with actual §8 elimination.
    The finite sum after specialization still uses the derivatives of F. -/
theorem input_eliminate42 (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R < p)
    {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    (f : MvPolynomial XY K) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2 * BuchiS8.A * p^21))
    (he : ExpCardCondition (energy p) f (43 * BuchiS8.A * p^21 / 27)) :
    let Q := homInput p (BuchiS8.gamma*p^21) f
    ∃ (G : MvPolynomial Pos K) (δ : ℝ) (L : List (Piece p Q BuchiS8.gamma cost δ))
        (z : WittVector p K), z.coeff 0 ≠ 0 ∧
      G ∈ supported K remaining ∧ δ ≤ (kappa : ℝ) ∧
      G ∈ submoduleDep_2 p (depInProof 3 22) K 1 δ ∧
      G = (L.map fun t => D p K t.I Q * t.A).sum ∧
      dehom z G ≠ 0 ∧ dehom z G ∈ supported K basePair ∧
      ExpCardCondition (baseWeight p) (dehom z G) (kappa*p^21) ∧
      dehom z G = (L.map fun t => dehom z (D p K t.I Q) * dehom z t.A).sum ∧
      ∀ t ∈ L, Finsupp.weight (raw3 p) t.I ≤ cost*p^21 ∧
        ExpCardCondition (raw3 p) t.A (kappa*p^21) ∧
        ExpCardCondition (raw3 p) (D p K t.I Q * t.A) (kappa*p^21) ∧
        ExpCardCondition (baseWeight p) (dehom z t.A) (kappa*p^21) ∧
        ExpCardCondition (baseWeight p)
          (dehom z (D p K t.I Q) * dehom z t.A) (kappa*p^21) := by
  intro Q
  have hf := clearing_bound p f hd he
  have hQ : Q ≠ 0 := by
    intro h
    apply hn
    have e := recover_input _ f hf
    rw [show homInput p (BuchiS8.gamma*p^21) f = 0 from h, map_zero] at e
    exact e.symm
  obtain ⟨G,δ,L,hG,hs,hδ,hhom,hsum,hw⟩ :=
    boundedEliminate42 p hp K Q hQ (input_homogeneous p _ f hf)
  obtain ⟨z,hz,h0⟩ := choose_dehom p G hG hs
  refine ⟨G,δ,L,z,hz,hs,hδ,hhom,hsum,h0,dehom_supported z G hs,?_,?_,?_⟩
  · apply dehom_bound z
    apply raw
    intro a ha
    exact (show asIdealEqP p 1 a = δ from hhom ha).trans_le hδ
  · rw [hsum,map_list_sum, List.map_map]
    simp only [Function.comp_def,map_mul]
  · intro t ht
    obtain ⟨hI,hA,hB⟩ := hw t ht
    refine ⟨hI,hA,hB,dehom_bound z hA,?_⟩
    rw [← map_mul]
    exact dehom_bound z hB

#print axioms input_eliminate42
end Arithmetic.WittCoordinateVanishing.Buchi06
