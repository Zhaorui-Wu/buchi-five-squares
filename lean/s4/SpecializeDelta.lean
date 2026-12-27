import SpecializeReduced
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}
  {K F : Type} [Field K] [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F]

/-- The polynomial matrix now represents multiplication by Δ f, not f.
Integrality over the base polynomial ring and a generic multiplication
basis suffice. Neither a norm equation for f nor its quotient-coefficient
heights nor conditions over zeros of the discriminant are assumed. -/
theorem markedNormOfDiscriminant {a f : F} {u b : AA} {D : Mark AA F}
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hx : D.x = algebraMap AA F u * f + algebraMap AA F b)
    (hu : Small u (24*B) ((B:ℝ)^70*l)) (hb : Small b (24*B) ((B:ℝ)^70*l))
    (M : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hk : ∀ i j, (M i j).natDegree ≤ B^4)
    (hc : ∀ i j r, r ≤ B^4 → absoluteLogHeight ((M i j).coeff r) ≤ (B:ℝ)^40*l)
    (Δ : Polynomial E) (hΔ : Δ ≠ 0)
    (hd : absoluteLogHeight Δ.leadingCoeff ≤ (B:ℝ)^40*l)
    (v : Basis (Fin n) K F)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hf : IsIntegral (Polynomial AA) f)
    (hm : (overAA M).map (algebraMap (Polynomial AA) K) =
      Algebra.leftMulMatrix v (Polynomial.aeval a (Δ.map E.val.toRingHom) * f)) :
    MarkedNorm a D l := by
  rw [← hev] at hm
  obtain ⟨q,hq,he⟩ := clearDiscriminant v (Δ.map E.val.toRingHom) f hf (overAA M) hm
  have hc' (j) := reducedCoefficient M hE hn hl hk hc Δ hΔ hd j (q j) (hq j)
  simp_rw [hev] at he
  exact ⟨ha,f,u,b,n,q,hx,hu,hb,hn,fun j => (hc' j).1,fun j i _ => (hc' j).2 i,he⟩

#print axioms markedNormOfDiscriminant
end Buchi.S4.Window.NF
