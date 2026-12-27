import SamplingMatrix
open Matrix Module
noncomputable section
namespace Buchi.S4

variable {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- From an injective matrix select an invertible square set of rows. -/
theorem chooseMinor (A : Matrix ι κ k) (h : Function.Injective A.mulVec) :
    ∃ r : κ ↪ ι, IsUnit (A.submatrix r id) := by
  classical
  obtain ⟨ρ,a,ha,hsp,hli⟩ := exists_linearIndependent' k A.row
  have : Finite ρ := Finite.of_injective a ha
  let _ := Fintype.ofFinite ρ
  have hcard : Fintype.card κ = Fintype.card ρ := by
    have hr := Matrix.vecMul_surjective_iff_rank_eq_card.mp
      (LinearIndependent.vecMul_surjective (M := A) (Matrix.mulVec_injective_iff.mp h))
    rw [A.rank_eq_finrank_span_row, ← hsp] at hr
    exact hr.symm.trans (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  let e := Fintype.equivOfCardEq hcard
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, Matrix.linearIndependent_row_iff_isUnit.mp ?_⟩
  exact hli.comp e e.injective

/-- One normalization row at a nonzero coordinate. -/
def augmented (A : Matrix ι κ k) (j : κ) : Matrix (Option ι) κ k :=
  Matrix.of fun i => i.elim (Pi.single j 1) A

def rhs (r : κ ↪ Option ι) : κ → k := fun i => (r i).elim 1 (fun _ => 0)

/-- Cramer certificate for a one-dimensional homogeneous kernel.
All extra entries are 0 or 1. The returned determinants share the same
normalization and square row selection. -/
theorem kernelMinors (A : Matrix ι κ k) (g : κ → k)
    (hk : ∀ c, A.mulVec c = 0 ↔ ∃ a : k, c = a • g) (j : κ) (hj : g j ≠ 0) :
    ∃ r : κ ↪ Option ι,
      let D := (augmented A j).submatrix r id
      D.det ≠ 0 ∧ ∀ i, g i / g j = (D.updateCol i (rhs r)).det / D.det := by
  let B := augmented A j
  have hin : Function.Injective B.mulVec := by
    intro c d he
    have h : B.mulVec (c-d) = 0 := by rw [mulVec_sub, he, sub_self]
    have h₁ : A.mulVec (c-d) = 0 := funext fun i => congrFun h (some i)
    have h₂ := congrFun h none
    change Pi.single j (1:k) ⬝ᵥ (c - d) = 0 at h₂
    rw [single_one_dotProduct] at h₂
    obtain ⟨a,ha⟩ := (hk _).mp h₁
    rw [ha, Pi.smul_apply, smul_eq_mul] at h₂
    rw [(mul_eq_zero.mp h₂).resolve_right hj, zero_smul] at ha
    exact sub_eq_zero.mp ha
  obtain ⟨r,hr⟩ := chooseMinor B hin
  let D := B.submatrix r id
  have hd : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp hr)
  refine ⟨r,hd,fun i => ?_⟩
  have hg := (hk g).mpr ⟨1, (one_smul k g).symm⟩
  have hu : D.mulVec g = g j • rhs r := by
    funext l
    change B (r l) ⬝ᵥ g = g j * ((r l).elim (1:k) (fun _ => 0))
    cases r l with
    | none =>
      change Pi.single j (1:k) ⬝ᵥ g = g j * 1
      rw [single_one_dotProduct, mul_one]
    | some x =>
      rw [Option.elim_some, mul_zero]
      exact congrFun hg x
  have hcr : D.det • g = g j • D.cramer (rhs r) := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hr)
    change D.mulVec _ = D.mulVec _
    rw [mulVec_smul, hu, mulVec_smul, mulVec_cramer, smul_comm]
  have h := congrFun hcr i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, cramer_apply] at h
  apply (div_eq_div_iff hj hd).mpr
  rw [mul_comm, h, mul_comm]

#print axioms kernelMinors
end Buchi.S4
