import SpecializeTraceDet
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}
  {K F : Type} [Field K] [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F]

def toBase (E : IntermediateField ℚ AA) (K : Type) [Field K] [Algebra (Polynomial AA) K] :
    Polynomial E →+* K :=
  (algebraMap (Polynomial AA) K).comp (mapRingHom E.val.toRingHom)

/-- Construct both the discriminant and the polynomial multiplication
matrix from ordinary and twisted trace pairings. No multiplication matrix,
nonvanishing proof or height estimate for either output is an input. -/
theorem markedNormOfTrace [Algebra.IsSeparable K F] {a f : F} {u b : AA} {D : Mark AA F}
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hx : D.x = algebraMap AA F u * f + algebraMap AA F b)
    (hu : Small u (24*B) ((B:ℝ)^70*l)) (hb : Small b (24*B) ((B:ℝ)^70*l))
    (G T : Matrix (Fin n) (Fin n) (Polynomial E))
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hl : 1 ≤ l)
    (hg : ∀ i j, TraceEntry (G i j) l) (ht : ∀ i j, TraceEntry (T i j) l)
    (v : Basis (Fin n) K F)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hf : IsIntegral (Polynomial AA) f)
    (hG : ∀ i j, toBase E K (G i j) = Algebra.trace K F (v i * v j))
    (hT : ∀ i j, toBase E K (T i j) = Algebra.trace K F (f * v j * v i)) :
    MarkedNorm a D l := by
  obtain ⟨hne,he⟩ := traceAction v (toBase E K) G T f hG hT
  have hD := traceDet G hE hn hl hg
  have hT' (i j : Fin n) : ((G.adjugate*T) i j).natDegree ≤ B^4 ∧
      ∀ t, absoluteLogHeight (((G.adjugate*T) i j).coeff t) ≤ (B:ℝ)^40*l := by
    rw [adjugateEntry]
    apply traceDet _ hE hn hl
    intro r s
    rw [Matrix.updateCol_apply]
    split
    · exact ht r j
    · exact hg r s
  refine markedNormOfDiscriminant ha hx hu hb (G.adjugate*T) hE hn hl
    (fun i j => (hT' i j).1) (fun i j r _ => (hT' i j).2 r) G.det hne
    (hD.2 G.det.natDegree) v hev hf ?_
  rw [← hev,IsScalarTower.algebraMap_apply (Polynomial AA) K F]
  exact he

#print axioms markedNormOfTrace
end Buchi.S4.Window.NF
