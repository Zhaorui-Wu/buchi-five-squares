import Uniformizable
import UniformExpansion
import UniformOrder
import UniformUnit
import UniformSubst
import UniformFraction

open AlgebraicFunctionFields.V
namespace Buchi.S4
noncomputable section

/-- Expand at the actual place, absorbing the unit factor of w by an
invertible change of parameter, then extend to the whole function field. -/
theorem uniformizable (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
    [Algebra k F] [submoduleInProof_4 k F] : Uniformizable k F := by
  intro p w hw
  have hw' : w ≠ 0 := by
    intro hz
    simp [hz,valuationSubringInProof.valuationIdentity] at hw
  let x : localR p := ⟨w,(p.vAddIffValuation _).mp hw.le⟩
  have hx : x ≠ 0 := fun h => hw' (congrArg Subtype.val h)
  obtain ⟨y,hy,hxy⟩ := local_factor p x hx
  let n := (p.valuationIdentity w).toNat
  have hn : 0 < n := by unfold n; omega
  obtain ⟨φ,hφ,_⟩ := uniformExpansion (piR p) (res p) (piR_ne_zero p) (res_piR p) (localR_step p)
  have hy' : (φ y).constantCoeff ≠ 0 := ((hy.map φ).map PowerSeries.constantCoeff).ne_zero
  obtain ⟨g,hg,he⟩ := uniformUnit (φ y) hy' n hn
  obtain ⟨ψ,hψ,horder⟩ := uniformSubst g hg
  let f := ψ.comp φ
  have hf (a : localR p) (ha : a ≠ 0) : (f a).order = ((p.valuationIdentity a).toNat : ℕ∞) :=
    (horder _).trans (uniform_order p φ hφ a ha)
  obtain ⟨ι,hi,hι⟩ := uniform_fraction p f hf
  refine ⟨ι,hi,?_⟩
  have hv : φ x = (PowerSeries.X*g)^n := by
    rw [hxy,map_mul,map_pow,hφ,← he,mul_pow]
  have herr : f x = PowerSeries.X^n := by
    change ψ (φ x) = _
    rw [hv,map_pow,hψ]
  exact (hι x).trans (congrArg (HahnSeries.ofPowerSeries ℤ k) herr)

#print axioms uniformizable
end
end Buchi.S4
