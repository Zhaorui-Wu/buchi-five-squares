import TraceRankBranch
import TransportPlaneSection

open IntermediateField AlgebraicFunctionFields.V Module Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m r : ℕ}
  {E : IntermediateField ℚ AA} {K I : Type} [Field K] [Algebra E K] [Fintype I]
  {q : valuationSubringInProof AA D}

/-- The free-coefficient dimension is at least ℓ(rq) = r, even when the
linear equations are written over the finite splitting field K. -/
theorem PointedPlane.branch_rank (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 1) (hq : q.valuationIdentity v < 0)
    (hr : 0 < r) (hr' : r ≤ 3) (hm : m = 4*B^2+8)
    (b : I → Row K) (φ : K →ₐ[E] AA)
    (hb : ∀ i, (b i).Realized φ v ((planeA P:D)*u) q r m (P.degreeOf 0)
      (planeGram (scaledOver E (planeA P) (planeQ P))).det) :
    r ≤ finrank K (solutions (system (P.degreeOf 0) m (below b))) := by
  obtain ⟨_,hn,_,w,hw⟩ := h.power htop
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v htop h.generic
  have hp := scaledDegrees (A := planeA P) (planeQ P) (planeQ_degree P htop)
  have hδ := gramEvalNe (E := E) (planeQ P) hn w hw hev hy
  let Δ := (planeGram (scaledOver E (planeA P) (planeQ P))).det
  have hΔ : Δ.map E.val.toRingHom = (planeGram (scaledPlane (planeA P) (planeQ P))).det :=
    (map_gram_det (mapRingHom E.val.toRingHom) (scaledOver E (planeA P) (planeQ P))).trans
      (congrArg (fun p => (planeGram p).det) (funext (scaledOver_map E (planeQ P))))
  have hn' := htop.trans_le hd
  have hc : P.degreeOf 0 * (2 * P.degreeOf 0 + r) ≤ m := by
    rw [hm]
    exact (Nat.mul_le_mul hn' (Nat.add_le_add (Nat.mul_le_mul_left 2 hn') hr')).trans
      (by decide +kernel)
  have hd' : Δ.natDegree ≤ m + P.degreeOf 0 := by
    rw [← natDegree_map_eq_of_injective E.val.toRingHom.injective,hΔ]
    exact (gramDegree _ hp hn').trans (by omega)
  apply solutions_lower _ φ.toRingHom v ((planeA P:D)*u) _ hδ q hg hr
  intro f hf
  obtain ⟨N,hN,he⟩ := boundedNumerator _ w hw (scaledRelation _ hn hy) hp h.trans_v hq hf
  rw [← hΔ] at he
  have hm' (i) := (hN i).trans hc
  exact ⟨N,hm',he,(below_extend_ker b φ.toRingHom N).mpr fun i =>
    (hb i).dvd hd' hq hf N hm' he⟩

#print axioms PointedPlane.branch_rank
end
end Buchi.S4
