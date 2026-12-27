import TraceFromRRInput

open Module Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
open RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {m n : ℕ} {l : ℝ}
  {L I : Type} [Field L] [NumberField L] [Algebra E L] [IsGalois E L] [Fintype I]
  {K F : Type} [Field K] [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F] [Algebra.IsSeparable K F]

omit [IsFractionRing (Polynomial AA) K] in
/-- Select the bounded numerator without having to know the marked
coordinates in advance. The residue class outside W is the only decision
that is needed before choosing a marking. -/
theorem choosePlaneNumerator {A : ℤ} {a x : F}
    (q : Fin n → Polynomial ℤ)
    (hn : n ≤ B) (hn' : 0 < n) (hl : 1 ≤ l)
    (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (r : I → Row L) (hm : m = 4*B^2+8) (hs : Closed E r)
    (he : ∀ i, 0 < (r i).e ∧ (r i).e ≤ B)
    (hα : ∀ i z, (r i).origin = some z →
      Polynomial.aeval z (planeGram (scaledOver E A q)).det = 0)
    (ho : ∀ i, ∃ b, (r i).order =
      (r i).threshold m n b (planeGram (scaledOver E A q)).det)
    (hpu : ∀ i, (r i).Puiseux (scaledOver E A q))
    (W : Submodule L (Fin n × Fin (m+1) → L))
    (hd : finrank L W < finrank L (solutions (system n m (below r)))) :
    ∃ N : Fin n → Polynomial E, NumeratorData N l ∧
      (∀ i, PowerSeries.X ^ (r i).order ∣ (r i).expand m N) ∧ coeffVector L m N ∉ W := by
  have hne : (planeGram (scaledOver E A q)).det ≠ 0 := by
    intro h
    apply gramEvalNe (E := E) q hn' v hv hev hy
    rw [h,Polynomial.map_zero,map_zero]
  have hdeg (i) : (scaledOver E A q i).natDegree ≤ n-i.val := by
    rw [← natDegree_map_eq_of_injective E.val.toRingHom.injective,scaledOver_map]
    exact scaledDegrees q hq i
  have hb (i) : (r i).Bounded l := by
    obtain ⟨b,hb⟩ := ho i
    have ht := (r i).threshold_le b _ hne (he i).2 hm hn (gramDegree _ hdeg hn)
    exact rowFromPlane q _ hn' hn hl hq hA hc hne (hα i) (he i).1 (he i).2
      (hb.le.trans ht) (hpu i)
  exact chooseOnBranches r hm hn hl hb hs W hd

/-- §4.2 to §4.3, with the analytic Puiseux estimates and the geometric
identifications left explicit. No height bound for roots, translated
equations, matrix entries or Riemann–Roch numerators is an input. -/
theorem markedNormOfBranches {A : ℤ} {a x : F} {D : Mark AA F}
    (q : Fin n → Polynomial ℤ) (hE : finrank ℚ E ≤ 24*B)
    (hn : n ≤ B) (hn' : 0 < n) (hl : 1 ≤ l)
    (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (r : I → Row L) (hm : m = 4*B^2+8) (hs : Closed E r)
    (he : ∀ i, 0 < (r i).e ∧ (r i).e ≤ B)
    (hα : ∀ i z, (r i).origin = some z →
      Polynomial.aeval z (planeGram (scaledOver E A q)).det = 0)
    (ho : ∀ i, ∃ b, (r i).order =
      (r i).threshold m n b (planeGram (scaledOver E A q)).det)
    (hpu : ∀ i, (r i).Puiseux (scaledOver E A q))
    (W : Submodule L (Fin n × Fin (m+1) → L))
    (hd : finrank L W < finrank L (solutions (system n m (below r))))
    (hint : ∀ N : Fin n → Polynomial E, (∀ i, (N i).natDegree ≤ m) →
      (∀ i, PowerSeries.X ^ (r i).order ∣ (r i).expand m N) →
      IsIntegral (Polynomial AA) (sectionValue A q a x N))
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hcoord : ∀ N : Fin n → Polynomial E, NumeratorData N l →
      (∀ i, PowerSeries.X ^ (r i).order ∣ (r i).expand m N) → coeffVector L m N ∉ W →
      ∃ u b : AA, D.x = algebraMap AA F u * sectionValue A q a x N + algebraMap AA F b ∧
        Small u (24*B) ((B:ℝ)^70*l) ∧ Small b (24*B) ((B:ℝ)^70*l)) :
    MarkedNorm a D l := by
  obtain ⟨N,hN,hdiv,hout⟩ := choosePlaneNumerator q hn hn' hl hq hA hc v hv hev hy
    r hm hs he hα ho hpu W hd
  obtain ⟨u,b,hx,hu,hb⟩ := hcoord N hN hdiv hout
  have hf := hint N (fun i => (hN.1 i).trans hm.ge) hdiv
  exact markedNormOfPlane ha hx hu hb q N hE hn hn' hl hq hA hc hN v hv hev hf hy
    (sectionSpec q N hn' v hv hev hy)

#print axioms choosePlaneNumerator
#print axioms markedNormOfBranches
end Buchi.S4.Window.NF
