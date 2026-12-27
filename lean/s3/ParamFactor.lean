import ThueWindow

/-! §3. Recover a primitive factor from an actual projected boundary point.
Univariate integer polynomials represent binary forms by homogenization
to the specified degree. Repeated factors of W are allowed. -/

open Polynomial IntermediateField Module
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param

local notation "K" => AlgebraicNumbers

variable {W P : ℤ[X]} {α : K}

theorem rootFactor (hW : W ≠ 0) (ha : aeval α W = 0) :
    ∃ P : ℤ[X], Irreducible P ∧ P ∣ W ∧ aeval α P = 0 := by
  induction W using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hW rfl).elim
  | unit _ hu => exact ((hu.map (aeval α)).ne_zero ha).elim
  | mul a p hn hp ih =>
    rw [map_mul, mul_eq_zero] at ha
    rcases ha with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    obtain ⟨q, hq, hd, he⟩ := ih hn h
    exact ⟨q, hq, dvd_mul_of_dvd_right hd _, he⟩

theorem mapDegree (P : ℤ[X]) :
    (P.map (algebraMap ℤ ℚ)).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) _

theorem parameterDegree (hP : P ≠ 0) (he : aeval α P = 0) :
    (minpoly ℚ α).natDegree ≤ P.natDegree := by
  have h : aeval α (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ K, ← aeval_def, he]
  rw [← mapDegree P]
  exact natDegree_le_of_dvd (minpoly.dvd ℚ α h)
    ((Polynomial.map_ne_zero_iff (IsFractionRing.injective ℤ ℚ)).mpr hP)

theorem projectedDegree {β : K} (hb : β ∈ ℚ⟮α⟯) :
    (minpoly ℚ β).natDegree ≤ (minpoly ℚ α).natDegree := by
  have hα : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  have hβ : IsAlgebraic ℚ β := Algebra.IsAlgebraic.isAlgebraic β
  have := adjoin.finiteDimensional hα.isIntegral
  rw [← adjoin.finrank hβ.isIntegral, ← adjoin.finrank hα.isIntegral]
  exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hb)

theorem factorChart (hi : Irreducible P) (hd : P.natDegree ≠ 0) :
    Squarefree (Thue.chart (MvPolynomial.map (algebraMap ℤ ℚ)
      (P.homogenize P.natDegree))) ∧
    (Thue.chart (MvPolynomial.map (algebraMap ℤ ℚ) (P.homogenize P.natDegree))).natDegree =
      P.natDegree := by
  rw [← homogenize_map]
  have he : Thue.chart ((P.map (algebraMap ℤ ℚ)).homogenize P.natDegree) =
      P.map (algebraMap ℤ ℚ) :=
    aeval_homogenize_X_one _ (mapDegree P).le
  rw [he]
  exact ⟨((hi.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hi).squarefree,
    mapDegree P⟩

#print axioms projectedDegree
#print axioms factorChart
end Buchi.S3.Param
