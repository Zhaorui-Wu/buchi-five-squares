import TraceFromRRCramer
import MordellReturnWindow

/-! Select a square subsystem, descend the solution and bound its height. -/
noncomputable section
namespace Buchi.S4

open Matrix Module Submodule NumberField Window Window.NF.RR
open MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
local notation "AA" => AlgebraicNumbers

/-- Finite columns suffice; the constraint index may be infinite. -/
theorem seedRows {ι κ k : Type} [Field k] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ k) (hin : ∀ x, A *ᵥ x = 0 → x = 0) :
    ∃ r : κ ↪ ι, IsUnit (A.submatrix r id) := by
  classical
  obtain ⟨ρ,f,hf,hsp,hli⟩ := exists_linearIndependent' k A.row
  have _ : Finite ρ := hli.finite
  let _ := Fintype.ofFinite ρ
  let T := A.submatrix f id
  have hi : Function.Injective T.mulVec := by
    intro x y he
    have hz : T *ᵥ (x-y) = 0 := by rw [mulVec_sub, he, sub_self]
    have ho (z : κ → k) (h : z ∈ span k (Set.range (A.row ∘ f))) :
        z ⬝ᵥ (x-y) = 0 := by
      induction h using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i,rfl⟩ := hv
        exact congrFun hz i
      | zero => simp
      | add z w _ _ h₁ h₂ => rw [add_dotProduct, h₁, h₂, zero_add]
      | smul c z _ h => rw [smul_dotProduct, h, smul_zero]
    apply sub_eq_zero.mp
    apply hin
    funext i
    exact ho (A.row i) (by rw [hsp]; exact subset_span ⟨i,rfl⟩)
  obtain ⟨r,hr⟩ := chooseMinor T hi
  exact ⟨⟨f ∘ r,hf.comp r.injective⟩, hr⟩

variable {ι : Type} {E : IntermediateField ℚ AA} [NumberField E] {l : ℝ}

private theorem seedCost (hl : 1 ≤ l) :
    2 * ((Fintype.card (Fin 6):ℝ)^2 * (1 + (B:ℝ)^49*l)) ≤ (B:ℝ)^54*l := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by decide)
  have hx : 1 ≤ (B:ℝ)^49*l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hl
  have hB : (144:ℝ)*B^49 ≤ (B:ℝ)^54 := by
    exact_mod_cast (show 144*B^49 ≤ B^54 by decide +kernel)
  rw [Fintype.card_fin, Nat.cast_ofNat]
  linarith only [hx, mul_le_mul_of_nonneg_right hB (zero_le_one.trans hl)]

/-- Cramer's rule for the six unknowns. Absolute heights avoid any dependence
on the degree of E, and the coefficients may initially be given in AA. -/
theorem seedCramer (M : ι → Fin 6 → E) (y : ι → E) (c : Fin 6 → AA) (hl : 1 ≤ l)
    (hM : ∀ j i, absoluteLogHeight (M j i) ≤ (B:ℝ)^49*l)
    (hy : ∀ j, absoluteLogHeight (y j) ≤ (B:ℝ)^49*l)
    (hin : ∀ u : Fin 6 → AA, (∀ j, ∑ i, u i * (M j i:AA) = 0) → u = 0)
    (hc : ∀ j, (y j:AA) = ∑ i, c i * (M j i:AA)) :
    ∃ v : Fin 6 → E, (∀ i, (v i:AA) = c i) ∧
      ∀ i, absoluteLogHeight (v i) ≤ (B:ℝ)^54*l := by
  let A : Matrix ι (Fin 6) AA := Matrix.of fun j i => (M j i:AA)
  have hi : ∀ u, A *ᵥ u = 0 → u = 0 := by
    intro u hu
    apply hin
    intro j
    simpa only [A, mulVec, dotProduct, of_apply, Pi.zero_apply, mul_comm]
      using congrFun hu j
  obtain ⟨r,hr⟩ := seedRows A hi
  let D : Matrix (Fin 6) (Fin 6) E := Matrix.of fun j => M (r j)
  let z : Fin 6 → E := fun j => y (r j)
  have hd : IsUnit D := by
    apply D.isUnit_iff_isUnit_det.mpr
    rw [isUnit_iff_ne_zero]
    have hdet : ((E.val.toRingHom).mapMatrix D).det ≠ 0 :=
      ((A.submatrix r id).isUnit_iff_isUnit_det.mp hr).ne_zero
    rw [← RingHom.map_det] at hdet
    exact fun h => hdet (by rw [h, map_zero])
  obtain ⟨v,hv⟩ := (mulVec_surjective_iff_isUnit.mpr hd) z
  refine ⟨v, ?_, ?_⟩
  · have he : (fun i => (v i:AA)) = c := by
      apply mulVec_injective_iff_isUnit.mpr hr
      funext j
      have he' : E.val (∑ i, M (r j) i * v i) = E.val (y (r j)) :=
        congrArg E.val (congrFun hv j)
      simp only [map_sum, map_mul] at he'
      change (∑ i, (M (r j) i:AA) * (v i:AA)) = (y (r j):AA) at he'
      change (∑ i, (M (r j) i:AA) * (v i:AA)) = ∑ i, (M (r j) i:AA) * c i
      rw [he', hc]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    exact congrFun he
  · have hh (i) : absoluteLogHeight ((D *ᵥ v) i) ≤ (B:ℝ)^49*l := by
      rw [hv]
      exact hy (r i)
    intro i
    exact (solutionHeight D (fun j k => hM (r j) k)
      (mulVec_injective_iff_isUnit.mpr hd) v hh i).trans (seedCost hl)

#print axioms seedCramer

end Buchi.S4
