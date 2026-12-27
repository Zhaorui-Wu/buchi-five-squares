import ComponentBound
import MomentCaps
import MomentExclude
import MomentCost
import PoweredDegree
import InitialRelation

open Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S9
open Buchi.S10
namespace Buchi.S11
noncomputable section

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
local notation "κ₈" => BuchiS8.kappa
local notation "λ₈" => BuchiS8.cost
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

local notation "D₁" => Buchi.S10.degreeCap

/- The §11.1 moment argument.  The four input blocks are the §6 polynomial,
§7 clearing, the chosen point and its moment data, and the cost filtration. -/
set_option maxHeartbeats 1500000 in
theorem localization [IsAlgClosed k] (hp : R₉ ^ 22 < p)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    (he₂ : ∀ u ∈ (MvPolynomial.rename slotEquiv f).support,
      1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*P₉)
    {S : Type} [CommRing S] [Algebra k S] (φ : PairSlots k 21 →+* S) (σ : S →+* S[X]) (s : Set S)
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
    {E₀ : Type} [Field E₀] (atPoint : k[X][X] →+* E₀)
    (U : k[X][X]) (hu : atPoint U ≠ 0)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i < 2^50*A₉)
    (h7 : ∀ i : Increments 21 →₀ ℕ, 2 * wt p i ≤ 6*S10.a*P₉ →
      φ (poweredPlane k p U *
        (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan σ s (2^50*A₉*P₉))
    {L : Type} [Field L] (b : S →+* L) (i : k) (hi : atPoint (C (X - C i)) ≠ 0)
    (U' T : S) (V W : ℕ → S)
    (hι : ∀ t : k, φ (poweredPlane k p (C (C t))) = algebraMap k S t)
    (dV : ∀ j ≤ 2*D₁, (σ (V j)).natDegree ≤ P₉)
    (dW : ∀ j ≤ 2*D₁, (σ (W j)).natDegree ≤ P₉)
    (dU : (σ U').natDegree ≤ P₉) (dT : (σ T).natDegree ≤ P₉)
    (hV : ∀ j ≤ 2*D₁, V j - (U' * φ (poweredPlane k p X)^j + T * W j) ∈ scaledSpan σ s 0)
    (hT : φ (poweredPlane k p (C (X - C i))) - T ∈ scaledSpan σ s 0)
    (hdet : (Matrix.of (fun r j : Fin (D₁+1) => b (V (r.val+j.val)))).det ≠ 0)
    (w : S → ℝ) (hw : CostBound k w) (wT c : ℝ) (hc : 0 ≤ c)
    (wx : w (φ (poweredPlane k p (C X))) ≤ 2) (wy : w (φ (poweredPlane k p X)) ≤ 2)
    (wv : ∀ j ≤ 2*D₁, w (V j) ≤ wT-2*c) :
    let t := stepTwo σ s T g₀ halfK P₉ w ((N₀ : ℝ)*(wT-c)+4*(R₉:ℝ)^2)
    let 𝒬 := family (φ.comp (poweredPlane k p)) σ b t R₉ N₀ halfK P₉
    (∃ B ∈ 𝒬, ∀ j ∈ B.support, (B.coeff j).natDegree+j < R₉) ∧
      ∀ G : k[X][X], (∀ V ∈ 𝒬, G ∣ V) → atPoint G ≠ 0 := by
  intro t 𝒬
  let ι := φ.comp (poweredPlane k p)
  have hσ (u : k) : (σ (algebraMap k S u)).natDegree = 0 := by
    rw [← hι]
    exact Nat.eq_zero_of_le_zero (powered_C_degree p φ σ hφ u)
  obtain ⟨hn',hg,hmul,htot,hclear⟩ := moment_caps
  obtain ⟨B,hB,dB,hspan⟩ := initial_relation p hp f hn hd he φ σ s hφ atPoint U hu du h7
  have sub : s ⊆ t := fun _ h => Or.inl h
  have mem : B ∈ 𝒬 :=
    first_mem sub ((Nat.le_add_right _ _).trans htot) hspan hB
      (fun j hj => (dB j hj).le.trans (Nat.le_self_pow (by decide) _))
  refine ⟨⟨B,mem,dB⟩,no_common_zero atPoint 𝒬 B hB mem ?_⟩
  intro F hf hpt hdiv
  have deg := component_bound p hp f hn hd he he₂ F hf φ σ s hφ atPoint hpt U hu du h7
    (fun A ha hne dg => hdiv A (first_mem sub hclear ha hne dg))
  obtain ⟨Q,hQ,hnot⟩ := moment_exclude ι σ s atPoint b F i R₉ P₉ D₁
    (by decide +kernel) (by decide +kernel) hf hpt hi B hB (hdiv B mem) dB deg U' T V W
    hι hσ (fun A d => powered_degree p φ σ hφ A R₉ d) dV dW dU (powered_X_degree p φ σ hφ)
    hV hT hdet N₀ g₀ hn' hg dT hspan halfK hmul htot w _
    (fun lam r Q dq => moment_cost w hw ι lam V r Q N₀ R₉ wT c hc hι wx wy wv dq)
  exact hnot (hdiv Q hQ)

#print axioms localization
end
end Buchi.S11
