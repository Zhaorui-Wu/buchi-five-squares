import PhysicalFrame
import MakeMark

open AlgebraicFunctionFields.V
namespace Buchi.S4
noncomputable section

variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {q : valuationSubringInProof k D} {X Z : D} {A R S T : k}

theorem PurePole.scale {n : ℤ} (hX : PurePole q n X) (hA : A ≠ 0) :
    PurePole q n (algebraMap k D A * X) := by
  refine ⟨?_,?_⟩
  · rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hX.mem
  · rw [map_mul,q.2.2 A hA,one_mul,hX.eq]

/-- A scaled split cubic gives the mark over the original splitting
field. The same multiplier on both coordinates avoids a square root. -/
theorem frame_cubic [IsAlgClosed k] [submoduleInProof_4 k D]
    (hg : genusImpl k D = 1) (hX : PurePole q 2 X) (hA : A ≠ 0)
    (hZ : (algebraMap k D A * Z)^2 =
      (algebraMap k D A * X - algebraMap k D R) *
      (algebraMap k D A * X - algebraMap k D S) *
      (algebraMap k D A * X - algebraMap k D T)) :
    ∃ m : Mark k D, m.q = q ∧ m.x = algebraMap k D A * X - algebraMap k D R ∧
      m.y = algebraMap k D A * Z ∧ m.a = S-R ∧ m.b = T-R := by
  have hp := hX.scale hA
  have hSR : S ≠ R := by
    rintro rfl
    exact noRepeated hg hp (z := algebraMap k D A * Z) S T (by rw [hZ]; ring)
  have hTR : T ≠ R := by
    rintro rfl
    exact noRepeated hg hp (z := algebraMap k D A * Z) T S (by rw [hZ]; ring)
  have hST : S ≠ T := by
    rintro rfl
    exact noRepeated hg hp (z := algebraMap k D A * Z) S R (by rw [hZ]; ring)
  have hq := valuationIdentityIdentity_10 hp.eq
  refine ⟨⟨q,algebraMap k D A * X - algebraMap k D R,algebraMap k D A * Z,S-R,T-R,
    sub_ne_zero.mpr hSR,sub_ne_zero.mpr hTR,fun h => hST (sub_left_inj.mp h),?_,
    (shiftPole q (by omega : q.valuationIdentity (algebraMap k D A * X) < 0) R).trans hq,
    ?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · rw [hZ,map_sub,map_sub]
    ring
  · intro P hP
    apply regularShift
    apply (P.vAddIffValuation _).mpr
    simpa [hP] using withZeroIff.mp hp.mem P

#print axioms frame_cubic
end
end Buchi.S4
