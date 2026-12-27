import ProjectComponent
import ProjectionFactorWindow
import WindowMassBasic

open MvPolynomial Buchi.S4 Buchi.S4.Window
namespace Buchi.S2
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ

/-- Keep the factor through a generic point, not just any factor through
the given integral point. Specialization is only needed on the kernel. -/
theorem bounded_component {R : Type} [CommRing R] [IsDomain R]
    (φ : Plane →+* R) (x z : ℤ) (specialize : ∀ G, φ G = 0 → eval ![x,z] G = 0)
    (J : Plane) (h : ℝ) (hne : J ≠ 0) (hz : φ J = 0)
    (hd : J.totalDegree ≤ B)
    (hW : coeffMass J ≤ ProjectionFactor.W (16*M) (dy 194 ^ 4 * (1+4*c*h))) :
    ∃ F : Plane, Irreducible F ∧ F ∣ J ∧ φ F = 0 ∧ eval ![x,z] F = 0 ∧
      0 < F.totalDegree ∧ F.totalDegree ≤ B ∧ 1 + coeffLogSup F ≤ L h := by
  obtain ⟨F,hF,hdiv,hφ⟩ := factor_in_kernel φ J hne hz
  have he := specialize F hφ
  refine ⟨F,hF,hdiv,hφ,he,?_,?_,ProjectionFactor.coeffLogSup_L h hdiv hne hd hW⟩
  · by_contra! hn
    have ht := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
    rw [ht,eval_C] at he
    exact hF.ne_zero (by rw [ht,he,map_zero])
  · obtain ⟨G,hg⟩ := hdiv
    have ng : G ≠ 0 := right_ne_zero_of_mul (hg ▸ hne : F*G ≠ 0)
    rw [hg,totalDegree_mul_of_isDomain hF.ne_zero ng] at hd
    exact (Nat.le_add_right _ _).trans hd

#print axioms bounded_component
end
end Buchi.S2
