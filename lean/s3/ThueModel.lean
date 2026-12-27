import ThueSections
import ThueChart

/-! From the separable chart of the binary form to the precise geometric
certificate required by Project 11. The model itself is not changed. -/

open AlgebraicFunctionFields.V IntermediateField MvPolynomial Buchi.S4
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Thue

local notation "K" => AlgebraicNumbers

theorem thueModel {j : ℕ} {J : MvPolynomial (Fin 2) K} {μ : K}
    (hj : 4 ≤ j) (hJ : J.IsHomogeneous j) (hμ : μ ≠ 0)
    (hp : (chart J).Separable) (hd : (chart J).natDegree = j) :
    HasLargeHeight (J - C μ) := by
  let p := Polynomial.C μ⁻¹ * chart J
  have hps : p.Separable := by
    apply PerfectField.separable_iff_squarefree.mpr
    apply (PerfectField.separable_iff_squarefree.mp hp).squarefree_of_dvd
    refine ⟨Polynomial.C μ, ?_⟩
    unfold p
    rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hμ, map_one, one_mul]
  have hpd : p.natDegree = j := by
    unfold p
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hμ), hd]
  obtain ⟨F, _, _, _, t, E, _, _, _, _, _, u, ht, hg, he, hm, htop⟩ :=
    kummerModel hps hpd hj
  have hu : u ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : j ≠ 0)] at he
    exact ht ⟨p, hps.ne_zero, (map_eq_zero _).mp he.symm⟩
  have hw := chartPoint hJ hμ hu he
  have hg' := kummerGenus ht hg hps hpd hj he hm htop
  exact ⟨thueIrred hj hJ hμ hu hm hw, E, inferInstance, inferInstance,
    algebraMap F E t / u, 1/u, genusImpl K E, chartTranscendental ht hu hj hm,
    chartGenerate hg hu htop, hw, by omega, publicGenus⟩

#print axioms thueModel
end Buchi.S3.Thue
