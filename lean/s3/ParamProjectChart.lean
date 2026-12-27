import ProjectChoicePoint
import ParamPole

/-! The affine parameter pole uses x/Z, whereas the geometric separation
criterion uses Z/x. Both are nonzero on the selected boundary orbit. -/
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S2.ProjectChoice
namespace Buchi.S3.Param
noncomputable section
local notation "KA" => AlgebraicNumbers
local notation "Gal" => KA ≃ₐ[ℚ] KA

def conjugates (Y : Fin 5 → KA) (σ : Gal) (j : Fin 5) := σ (Y j)
def normalizedRow (Y : Fin 5 → KA) (i j : Fin 5) := Y j / Y i
def projectedPole (Y : Fin 5 → KA) (i : Fin 5) (t : ℕ) := Y i / Z t Y

variable {Y : Fin 5 → KA} {i : Fin 5} {t : ℕ}

lemma Z_conjugate (Y : Fin 5 → KA) (t : ℕ) (σ : Gal) :
    Z t (conjugates Y σ) = σ (Z t Y) := by
  simp only [Z,conjugates,map_sum,map_mul,map_pow,map_natCast]

lemma Z_scale {a b : Fin 5 → KA} (t : ℕ) {c : KA} (h : ∀ j, a j = c*b j) :
    Z t a = c * Z t b := by
  rw [Z,Z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h, mul_left_comm]

/-- It suffices to separate a finite list of scalar representatives
covering the conjugates. The list can include repeated directions. -/
theorem cover_good {I : Type} {a : I → Fin 5 → KA}
    (hg : BoundaryGood t a i)
    (hc : ∀ σ : Gal, ∃ p c, c ≠ (0:KA) ∧ ∀ j, a p j = c * σ (Y j)) :
    BoundaryGood t (conjugates Y) i := by
  constructor
  · intro σ hz
    obtain ⟨p,c,hc,hp⟩ := hc σ
    apply hg.nonzero p
    rw [Z_scale (b := conjugates Y σ) t hp,hz,mul_zero]
  · intro σ τ hσ hτ hz j
    obtain ⟨p,c,hc',hp⟩ := hc σ
    obtain ⟨q,d,hd',hq⟩ := hc τ
    have hn := hg.slope p q (by rw [hp]; exact mul_ne_zero hc' hσ)
      (by rw [hq]; exact mul_ne_zero hd' hτ)
    have hs : Z t (a p) / a p i = Z t (a q) / a q i := by
      rw [Z_scale (b := conjugates Y σ) t hp,Z_scale (b := conjugates Y τ) t hq,
        hp,hq,mul_div_mul_left _ _ hc',mul_div_mul_left _ _ hd']
      exact hz
    have he := hn hs j
    rw [hp,hp,hq,hq,mul_div_mul_left _ _ hc',mul_div_mul_left _ _ hd'] at he
    exact he

theorem project_chart (hn : ∃ j, Y j ≠ 0)
    (hy : ∀ j, Y j^2 = Y 0^2 + j.val*(Y 1^2-Y 0^2)) :
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ ∀ σ : Gal, conjugates Y σ i ≠ 0 := by
  refine orbit_chart (conjugates Y) ?_ ?_ ?_
  · obtain ⟨j,hj⟩ := hn
    intro σ h
    exact ((map_ne_zero σ).mpr hj) (congrFun h j)
  · intro σ
    refine ⟨σ (Y 0^2),σ (Y 1^2-Y 0^2), fun j => ?_⟩
    simpa only [conjugates,map_add,map_mul,map_natCast,map_pow] using congrArg σ (hy j)
  · intro σ τ
    refine ⟨(σ.symm.trans τ).toRingEquiv,1,one_ne_zero,fun j => ?_⟩
    change τ (Y j) = 1 * τ (σ.symm (σ (Y j)))
    rw [σ.symm_apply_apply,one_mul]

theorem project_fixed (hi : Y i ≠ 0) (hg : BoundaryGood t (conjugates Y) i)
    (σ : Gal) (hs : σ (projectedPole Y i t) = projectedPole Y i t) (j : Fin 5) :
    σ (normalizedRow Y i j) = normalizedRow Y i j := by
  let e : Gal := 1
  have hz : Z t (conjugates Y σ) / conjugates Y σ i =
      Z t (conjugates Y e) / conjugates Y e i := by
    rw [Z_conjugate]
    change σ (Z t Y) / σ (Y i) = Z t Y / Y i
    rw [projectedPole, map_div₀] at hs
    simpa only [inv_div] using congrArg Inv.inv hs
  have h := hg.slope σ e ((map_ne_zero σ).mpr hi) hi hz j
  rw [normalizedRow, map_div₀]
  exact h

theorem project_mem (hi : Y i ≠ 0) (hg : BoundaryGood t (conjugates Y) i) (j : Fin 5) :
    normalizedRow Y i j ∈ poleField (projectedPole Y i t) :=
  separated_mem _ _ (fun σ hs => project_fixed hi hg σ hs j)

#print axioms project_mem
end
end Buchi.S3.Param
