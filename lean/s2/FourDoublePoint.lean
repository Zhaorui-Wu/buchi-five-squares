import FourCurve

open WeierstrassCurve
namespace Buchi.S2.FourKind

variable {r : FourKind}

/-- A homogeneous version of the group-law duplication formula, including
    the point at infinity and the vertical-tangent case. -/
theorem xRep_double (P : r.curve.Point) :
    ∃ t : ℚ, t ≠ 0 ∧
      t * (P+P).xRep 0 = (P.xRep 0 ^ 2 - r.c * (r.e:ℚ) * P.xRep 1 ^ 2)^2 ∧
      t * (P+P).xRep 1 = 4 * P.xRep 0 * P.xRep 1 *
        (P.xRep 0 + r.c * P.xRep 1) * (P.xRep 0 + r.e * P.xRep 1) := by
  obtain ⟨t,ht,he⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x P
  rw [sub_self, Affine.Point.sym2x_eq, Affine.Point.xRep_zero] at he
  have h2 : r.curve.b₂ = 4*((r.c:ℚ)+r.e) := by simp [b₂,curve]
  have h4 : r.curve.b₄ = 2*((r.c:ℚ)*r.e) := by simp [b₄,curve]
  have h6 : r.curve.b₆ = 0 := by simp [b₆,curve]
  have h8 : r.curve.b₈ = -((r.c:ℚ)*r.e)^2 := by simp [b₈,curve]
  refine ⟨t,ht,?_,?_⟩
  · have h := congrFun he 0
    simp [Affine.Point.sym2x, addSubMap, h4,h6,h8] at h
    refine h.trans ?_
    ring
  · have h := congrFun he 1
    simp [Affine.Point.sym2x, addSubMap, h2,h4,h6] at h
    refine h.trans ?_
    ring

#print axioms xRep_double
end Buchi.S2.FourKind
