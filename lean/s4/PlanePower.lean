import PlanePowerEquation
import PlanePowerBasis
import MarkIntegralPlane
import P.NumberFieldHouses.PlaneModels.SubEqWithZero

/-! The §4.1 integer input and the §4.2 numerator identity suffice for
the marked norm. No power basis, leading coefficient or auxiliary
fraction-field instance is required as input. -/
open AlgebraicFunctionFields.V Polynomial Module IntermediateField
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF
noncomputable section

local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {l : ℝ} {F : Type} [Field F] [Algebra AA F]

theorem planePower (P : Plane) (x a : F)
    (hi : Irreducible (MvPolynomial.map (algebraMap ℤ AA) P))
    (hr : MvPolynomial.aeval ![x,a] P = 0) (htop : P.degreeOf 0 = P.totalDegree)
    (hg : AA⟮a,x⟯ = ⊤) (ha : Transcendental AA a) :
    planeA P ≠ 0 ∧ 0 < P.degreeOf 0 ∧ finrank AA⟮a⟯ F = P.degreeOf 0 ∧
      ∃ v : Basis (Fin (P.degreeOf 0)) AA⟮a⟯ F, ∀ i, v i = ((planeA P:F)*x)^i.val := by
  have hP : P ≠ 0 := fun e => hi.ne_zero (by rw [e,map_zero])
  have hA := planeA_ne P hP htop
  obtain ⟨hn,hd⟩ := planeRank P x a hi hr hg ha
  exact ⟨hA,hn,hd,planeBasis x a (planeA P) hA hg hn hd⟩

theorem planeHeight (P : Plane) (hL : 1 + coeffLogSup P ≤ l) :
    1 ≤ l ∧ |(planeA P:ℝ)| ≤ Real.exp l ∧
      ∀ i t, |((planeQ P i).coeff t : ℝ)| ≤ Real.exp l := by
  have h₀ : 0 ≤ coeffLogSup P := Real.log_nonneg (by exact_mod_cast le_max_right _ (1:ℕ))
  have hc := planeSliceHeight P (planeCoeffHeight P (show coeffLogSup P ≤ l by linarith))
  exact ⟨by linarith, hc _ _, fun i t => hc i.val t⟩

theorem markedNormOfEquation [submoduleInProof_4 AA F]
    {E : IntermediateField ℚ AA} [NumberField E] {a x f : F} {u b : AA} {D : Mark AA F}
    (P : Plane)
    (hi : Irreducible (MvPolynomial.map (algebraMap ℤ AA) P))
    (hr : MvPolynomial.aeval ![x,a] P = 0) (htop : P.degreeOf 0 = P.totalDegree)
    (hg : AA⟮a,x⟯ = ⊤) (ht : Transcendental AA a)
    (hd : P.totalDegree ≤ B) (hL : 1 + coeffLogSup P ≤ l)
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hx : D.x = algebraMap AA F u * f + algebraMap AA F b)
    (hu : Small u (24*B) ((B:ℝ)^70*l)) (hb : Small b (24*B) ((B:ℝ)^70*l))
    (hp : D.q.valuationIdentity a < 0)
    (N : Fin (P.degreeOf 0) → Polynomial E)
    (hE : finrank ℚ E ≤ 24*B) (hN : NumeratorData N l)
    (he : Polynomial.aeval a ((planeGram (scaledOver E (planeA P) (planeQ P))).det.map
        E.val.toRingHom) * f =
      ∑ i : Fin (P.degreeOf 0), Polynomial.aeval a ((N i).map E.val.toRingHom) *
        ((planeA P:F)*x)^i.val) :
    MarkedNorm a D l := by
  obtain ⟨_,hn,_,v,hv⟩ := planePower P x a hi hr htop hg ht
  have : FiniteDimensional AA⟮a⟯ F := Module.Finite.of_basis v
  obtain ⟨hl,hA,hc⟩ := planeHeight P hL
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 ht
  exact markedNormAtPole ha hx hu hb (planeQ P) N hE (htop.trans_le hd) hn hl
    (planeQ_degree P htop) hA hc hN v hv hev hp (planeEquation P x a htop hr) he

#print axioms planePower
#print axioms markedNormOfEquation
end
end Buchi.S4.Window.NF
