import TraceFromRRSelect
import TraceFromRRSection

open Module Polynomial MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
open RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {m n : ℕ} {l : ℝ}
  {L I : Type} [Field L] [NumberField L] [Algebra E L] [IsGalois E L] [Fintype I]
  {K F : Type} [Field K] [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F] [Algebra.IsSeparable K F]

/-- From the finite system cutting out L(2q), choose an E-rational
numerator outside the constants and apply the marked norm construction.
The two remaining geometric inputs certify regularity of sections and
the affine change of coordinates from a nonconstant small section. -/
theorem markedNormOfRR {A : ℤ} {a x : F} {D : Mark AA F}
    (q : Fin n → Polynomial ℤ) (hE : finrank ℚ E ≤ 24*B)
    (hn : n ≤ B) (hn' : 0 < n) (hl : 1 ≤ l)
    (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (M : Matrix I (Fin n × Fin (m+1)) L) (hm : m = 4*B^2+8)
    (hM : ∀ i j, absoluteLogHeight (M i j) ≤ (B:ℝ)^14*l) (hs : Stable E M)
    (W : Submodule L (Fin n × Fin (m+1) → L))
    (hd : finrank L W < finrank L (solutions M))
    (hint : ∀ N : Fin n → Polynomial E, (∀ i, (N i).natDegree ≤ m) →
      M.mulVec (coeffVector L m N) = 0 → IsIntegral (Polynomial AA) (sectionValue A q a x N))
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hcoord : ∀ N : Fin n → Polynomial E, NumeratorData N l →
      M.mulVec (coeffVector L m N) = 0 → coeffVector L m N ∉ W →
      ∃ u b : AA, D.x = algebraMap AA F u * sectionValue A q a x N + algebraMap AA F b ∧
        Small u (24*B) ((B:ℝ)^70*l) ∧ Small b (24*B) ((B:ℝ)^70*l)) :
    MarkedNorm a D l := by
  obtain ⟨N,hN,hker,hout⟩ := chooseNumerator M hm hn hl hM hs W hd
  obtain ⟨u,b,hx,hu,hb⟩ := hcoord N hN hker hout
  have hf := hint N (fun i => (hN.1 i).trans hm.ge) hker
  exact markedNormOfPlane ha hx hu hb q N hE hn hn' hl hq hA hc hN v hv hev hf hy
    (sectionSpec q N hn' v hv hev hy)

#print axioms markedNormOfRR
end Buchi.S4.Window.NF
