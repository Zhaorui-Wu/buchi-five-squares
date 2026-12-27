import BoxExtension
import PrimeExtension
import SecondJetLift
import SecondBudget
import RestoreFinal

open Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S9
noncomputable section

variable {k E J : Type} [Field k] [Field E] [Algebra k E] (p : ℕ) [Fact p.Prime]
local notation "R₉" => BuchiS8.R
local notation "P₉" => p ^ 21

/-- Remaining homogeneous data. The low generators are required to specialize
    to derivatives of the actual first witness, not just a new unit ideal. -/
structure SecondPresentation [Fintype J] (c : k[X][X]) {x v : E}
    {G : (Slots k 21)[X]} (jets : SecondJetInput p x v G J) where
  I : Type
  H : SecondSlots k
  d : ℕ
  U : I → SecondSlots k
  u : I → ℕ
  hH : Prime H
  hd : MvPolynomial.IsWeightedHomogeneous (secondWeight p) H d
  hF : flattenSecond k H = (curveStar P₉ c).map MvPolynomial.C
  ht : H ∈ MvPolynomial.supported k secondRetained
  hdR : d ≤ R₉ * P₉
  hu : ∀ i, MvPolynomial.IsWeightedHomogeneous (secondWeight p) (U i) (u i)
  low : ∀ i, ∃ j β, Finsupp.weight (slotWeight p) β ≤ P₉ ∧
    flattenSecond k (U i) = secondVertical p β (jets.lift j)
  rows : ∃ (K : Type) (_ : Field K) (_ : Infinite K) (_ : Algebra k K)
      (_ : CharP K p) (_ : PerfectRing K p)
      (s : Reduction.System (secondLength p) (rawSide p) (rawSide p)
        (secondWeight p) P₉ (secondE*P₉)
        (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (U i)))))
      (τ L D : Type) (_ : Field L) (_ : Infinite L) (_ : Field D) (_ : Algebra D L)
      (base : MvPolynomial (Fin 21) E →+* MvPolynomial (Fin 21) D)
      (φ : SecondSlots K →+* MvPolynomial τ L)
      (M : Option (Fin 21) × J → L) (ρ : Fin 21 → τ),
      Reduction.System.Chart (MvPolynomial.map (algebraMap k K) H) secondRetained φ ∧
      AlgebraicIndependent D M ∧ s.WittRows p φ M
        (fun j => base (curveValue (aeval (R := k) x).toRingHom v (jets.lift j))) ρ

variable {p} [Fintype J] [IsAlgClosed k] [CharP k p] [PerfectRing k p] [CharP E p]
    {x v : E} {G : (Slots k 21)[X]} {jets : SecondJetInput p x v G J}
    {c : k[X][X]}

theorem SecondPresentation.contract (a : SecondPresentation p c jets) :
    ∃ n, Witness (secondWeight p) secondRetained a.H a.d a.U a.u n ∧ n < R₉^23 * P₉ := by
  obtain ⟨K,_,_,_,_,_,s,τ,L,D,_,_,_,_,base,φ,M,ρ,ch,hM,hs⟩ := a.rows
  have hT : Ideal.span (Set.range (fun j =>
      base (curveValue (aeval (R := k) x).toRingHom v (jets.lift j)))) = ⊤ := by
    simp_rw [← jets.specialize]
    rw [show (fun j => base (jets.T j)) = base ∘ jets.T from rfl,
      Set.range_comp, ← Ideal.map_span, jets.hT, Ideal.map_top]
  exact witness_via_extension K (fun n => n < R₉^23*P₉) a.hd a.ht a.hu
    (fun hd ht hu => box_second_witness p (by simp [SecondIdx])
      (prime_extension K a.hH) hd ht a.hdR hu s ch hM hT hs)

#print axioms SecondPresentation.contract
end
end Buchi.S9
