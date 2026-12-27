import Eliminate06
import P.AbcPolynomialMethod.DerivativeIdealElimination.Comp

open BuchiS8 MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory

namespace Arithmetic.WittCoordinateVanishing.Buchi06

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
local notation "Depth" => depInProof 3 22
local notation "Poly" => idealMvPowerSeries K Depth

/-- Keep individual products in the projection of Comp.depMemSubmodule. -/
structure Piece (p : ℕ) [Fact p.Prime] (Q : Poly) (γ c δ : ℝ) where
  I : ProjectiveVarietiesCondition Depth
  A : Poly
  order : asIdealEqP p 1 I ≤ c
  homogeneous : A ∈ submoduleDep_2 p Depth K 1 (δ - (γ - asIdealEqP p 1 I))
  bounded : A ∈ submoduleDep p Depth K 1 δ
  product : D p K I Q * A ∈ submoduleDep_2 p Depth K 1 δ

private theorem projectedList {γ c δ : ℝ} {Q G : Poly}
    (hQ : Q ∈ submoduleDep_2 p Depth K 1 γ) (hg : G ∈ idealDep p c Q) (B : Poly) :
    ∃ L : List (Piece p Q γ c δ),
      comp p Depth K δ (G * B) = (L.map fun t => D p K t.I Q * t.A).sum := by
  induction hg using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' h h' =>
      obtain ⟨L, hL⟩ := h
      obtain ⟨M, hM⟩ := h'
      exact ⟨L ++ M, by rw [mul_add, map_add, hL, hM, List.map_append, List.sum_append]⟩
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · exact ⟨[], by simp [h0]⟩
      have hD := depMembership_10 I hQ
      have hA := monomialMemDep_3 (p := p) 1 a b
      have hx := mulMemDep_3 hD hA
      by_cases he : δ = γ - asIdealEqP p 1 I + asIdealEqP p 1 a
      · rw [← he] at hx
        have ha : δ - (γ - asIdealEqP p 1 I) = asIdealEqP p 1 a := by linarith
        refine ⟨[⟨I, monomial a b, hI, by rw [ha]; exact hA, ?_, hx⟩], ?_⟩
        · refine depIffSupport.2 fun a' ha' => ?_
          linarith [depIffSupport_2.1 hA a' ha', valueNonneg_67 h0 hD]
        · simp [depEqQ_2 hx]
      · exact ⟨[], by rw [depEqZero_12 hx he]; rfl⟩
  | zero => exact ⟨[], by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L,hL⟩ := hx B
    obtain ⟨M,hM⟩ := hy B
    exact ⟨L ++ M, by rw [add_mul, map_add, hL, hM, List.map_append, List.sum_append]⟩
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _

private theorem homogeneousBound {Q : Poly} {δ γ : ℝ}
    (h : Q ∈ submoduleDep_2 p Depth K 1 δ) (hle : δ ≤ γ) :
    Q ∈ submoduleDep p Depth K 1 γ :=
  depIffSupport.2 fun a ha => (depIffSupport_2.1 h a ha).trans_le hle

private theorem pickComponent {G : Poly} {S : Set Pos}
    (hne : G ≠ 0) (hs : G ∈ supported K S)
    (hg : ExpCardCondition (fun i : Pos => p ^ i.1.2) G (kappa*p^21)) :
    ∃ δ : ℝ, δ ≤ (kappa : ℝ) ∧ comp p Depth K δ G ≠ 0 ∧
      comp p Depth K δ G ∈ supported K S ∧
      comp p Depth K δ G ∈ submoduleDep_2 p Depth K 1 δ := by
  classical
  obtain ⟨a, ha⟩ := support_nonempty.2 hne
  let δ := asIdealEqP p 1 a
  have hle : δ ≤ (kappa : ℝ) :=
    (Buchi.S8.weightBound (fun i : Pos => i.1.2) p (Fact.out : p.Prime).pos a kappa).mpr (hg a ha)
  have hcoeff (b : ProjectiveVarietiesCondition Depth) :
      (comp p Depth K δ G).coeff b = if asIdealEqP p 1 b = δ then G.coeff b else 0 := by
    unfold comp
    rw [coeff_weightedHomogeneousComponent]
    simp [asIdealEqP]
  refine ⟨δ, hle, ?_, ?_, ?_⟩
  · intro h
    apply mem_support_iff.mp ha
    simpa [h,δ] using (hcoeff a).symm
  · apply mem_supported.mpr
    intro v hv
    obtain ⟨b,hb,hv⟩ := (mem_vars_iff_mem_support v).mp hv
    apply mem_supported.mp hs
    refine (mem_vars_iff_mem_support v).mpr ⟨b,mem_support_iff.mpr ?_,hv⟩
    intro he
    apply mem_support_iff.mp hb
    simp [hcoeff,he]
  · refine depIffSupport_2.2 fun b hb => ?_
    by_contra he
    apply mem_support_iff.mp hb
    simp [hcoeff,he]

/-- §8.1 before specialization of the third vector. The input is now
    homogeneous; no bounded ideal-membership hypothesis is assumed. -/
theorem boundedEliminate42 (p : ℕ) [Fact p.Prime] (hp : BuchiS8.R < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (Q : idealMvPowerSeries K Depth) (hne : Q ≠ 0)
    (hQ : Q ∈ submoduleDep_2 p Depth K 1 (BuchiS8.gamma : ℝ)) :
    ∃ (G : idealMvPowerSeries K Depth) (δ : ℝ)
      (L : List (Piece p Q BuchiS8.gamma cost δ)),
      G ≠ 0 ∧ G ∈ supported K {v : Pos | v.1.2 = 0 ∨ v.1.1.val = 2} ∧
      δ ≤ (kappa : ℝ) ∧ G ∈ submoduleDep_2 p Depth K 1 δ ∧
      G = (L.map fun t => D p K t.I Q * t.A).sum ∧
      ∀ t ∈ L, Finsupp.weight (fun i : Pos => p ^ i.1.2) t.I ≤ cost*p^21 ∧
        ExpCardCondition (fun i : Pos => p ^ i.1.2) t.A (kappa*p^21) ∧
        ExpCardCondition (fun i : Pos => p ^ i.1.2) (D p K t.I Q * t.A) (kappa*p^21) := by
  obtain ⟨G,hn,hs,hg,hw⟩ := eliminate42 p hp K Q hne (homogeneousBound hQ le_rfl)
  obtain ⟨δ,hle,h0,hS,hδ⟩ := pickComponent hn hs hw
  obtain ⟨L,hL⟩ := projectedList (δ := δ) hQ hg 1
  rw [mul_one] at hL
  refine ⟨_,δ,L,h0,hS,hle,hδ,hL,?_⟩
  intro t _
  refine ⟨(Buchi.S8.weightBound (fun i : Pos => i.1.2) p (Fact.out : p.Prime).pos
    t.I cost).mp t.order, raw ?_, raw (homogeneousBound t.product hle)⟩
  exact depIffSupport.2 fun a ha => (depIffSupport.1 t.bounded a ha).trans hle

#print axioms boundedEliminate42
end Arithmetic.WittCoordinateVanishing.Buchi06
