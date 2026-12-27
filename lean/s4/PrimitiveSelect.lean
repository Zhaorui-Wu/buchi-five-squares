import PrimitiveBudget
import PrimitiveChoice

open AlgebraicFunctionFields.V Module IntermediateField
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window
noncomputable section
local notation "K" => AlgebraicNumbers

variable {Ω A : Type} [Field Ω] [Algebra K Ω]

theorem evalCombination [submoduleInProof_4 K Ω] {P : Type} [Fintype P]
    (z : P → Ω) (c : P → ℕ) (Q : valuationSubringInProof K Ω)
    (hr : ∀ i, Q.1 (z i) ≤ 1) :
    Q.ev (∑ i, (c i:Ω) * z i) = ∑ i, (c i:K) * Q.ev (z i) := by
  let p : MvPolynomial P K := ∑ i, MvPolynomial.C (c i:K) * MvPolynomial.X i
  simpa [p] using (Q.mvPolynomialIdentity_35 z hr p).2

def FamilyRows (x : Ω) (u : A → Ω) (l : ℝ) : Prop :=
  let n := finrank K⟮x⟯ Ω
  ∀ P : Fin (n^2+1) → valuationSubringInProof K Ω, Function.Injective P →
    (∀ i, (natDegreeBound K x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:K)) →
    SynchronizedRaw (fun j i => (P i).ev (u j)) ((B:ℝ)^85 * l)

def SelectedRows (x y : Ω) (l : ℝ) : Prop :=
  let n := finrank K⟮x⟯ Ω
  ∀ P : Fin (n^2+1) → valuationSubringInProof K Ω, Function.Injective P →
    (∀ i, (natDegreeBound K x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:K)) →
    RawBudget (fun i => (P i).ev y) ((B:ℝ)^86 * l)

variable [submoduleInProof_4 K Ω]

/-- A primitive coordinate with all three controls retained. The original
family may be infinite; only the selected witnesses enter the sum. -/
theorem selectCoordinate {x : Ω} (hx : Transcendental K x)
    (hn : finrank K⟮x⟯ Ω ≤ 32 * B) (u : A → Ω)
    (hg : adjoin K⟮x⟯ (Set.range u) = ⊤)
    (hp : ∀ j, u j ∈ pImpl (natDegreeBound K x)⁻)
    (ι : Ω →+* LaurentSeries K) (w : A → PowerSeries ℚ)
    (hw : ∀ j, ι (u j) = rationalGerm (w j))
    {l : ℝ} (hl : 1 ≤ l) (hb : FamilyRows x u l) :
    ∃ (y : Ω) (t : PowerSeries ℚ), K⟮x,y⟯ = ⊤ ∧ y ∈ pImpl (natDegreeBound K x)⁻ ∧
      ι y = rationalGerm t ∧ SelectedRows x y l := by
  have : FiniteDimensional K⟮x⟯ Ω := finiteDimensionalInProof hx
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨P, _, g, c, hcard, hc, htop⟩ := smallPrimitive u hg
  let y := ∑ i, (c i:Ω) * u (g i)
  refine ⟨y, ∑ i, (c i:PowerSeries ℚ) * w (g i), ?_, ?_, ?_, ?_⟩
  · rw [← adjoin_simple_adjoin_simple K x y, show K⟮x⟯⟮y⟯ = ⊤ from htop, restrictScalars_top]
  · apply Submodule.sum_mem
    intro i _
    simpa [Algebra.smul_def] using
      (Submodule.smul_mem (pImpl (natDegreeBound K x)⁻) (c i:K) (hp (g i)))
  · simp only [y,map_sum,map_mul,map_natCast,hw]
  · let n := finrank K⟮x⟯ Ω
    intro Q hQ hreg
    have he : (fun i => (Q i).ev y) =
        fun i => ∑ j, (c j:K) * (Q i).ev (u (g j)) := by
      funext i
      exact evalCombination (u ∘ g) c (Q i) (fun j => sampleRegular hp _ (hreg i).1 (g j))
    rw [he]
    have hle : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
    exact primitiveBudget _ c hn (hcard.le.trans hle) (fun i => (hc i).2.trans
      (hle.trans (Nat.le_succ _))) hl ((hb Q hQ hreg).reindex g)

#print axioms selectCoordinate
end
end Buchi.S4.Window
