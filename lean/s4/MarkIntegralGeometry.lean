import MarkIntegral

/-! Construction at an actual pole of the projection, and the marked
    coordinates needed for polynomial trace and norm computations. -/
open AlgebraicFunctionFields.V Polynomial
namespace Buchi.S4
noncomputable section

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F] {a f : F}

/-- A nonconstant coordinate has a pole: the principal divisor has degree
    zero, so it cannot be effective unless the coordinate is constant. -/
theorem exists_projection_pole (ht : Transcendental k a) :
    ∃ q : valuationSubringInProof k F, q.valuationIdentity a < 0 := by
  by_contra! h
  have hd : 0 ≤ natDegreeBound k a := by
    rw [Finsupp.le_def]
    intro q
    rw [Finsupp.zero_apply, valuationIdentityIdentity_3]
    exact h q
  have he := dEqE_4 hd (by rw [pderivLeTotalDegree, map_zero])
  exact (transcendentalIffRange.mp ht) (rangeIff_8.mp he.symm)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem exact_pole {q : valuationSubringInProof k F} {n : ℤ}
    (hf : f ≠ 0) (hp : q.valuationIdentity f = -n)
    (hreg : ∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity f) :
    PurePole q n f := by
  refine ⟨(valuationIdentityIff_3 hf).mpr ?_, by rw [q.subtypeIdentity hf, hp, neg_neg]⟩
  intro P
  by_cases h : P = q
  · subst P
    rw [Finsupp.single_eq_same, hp]
  · simpa [h] using hreg P h

namespace Mark
variable (M : Mark k F)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem x_purePole : PurePole M.q 2 M.x := exact_pole M.x_ne M.pole M.regular

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem y_purePole : PurePole M.q 3 M.y := exact_pole M.y_ne M.yPole M.yRegular

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
/-- An affine presentation of the marked abscissa cannot have zero slope.
    Inverting it preserves the exact pole at q and regularity elsewhere. -/
theorem affine_purePole {u b : k}
    (hx : M.x = algebraMap k F u * f + algebraMap k F b) : PurePole M.q 2 f := by
  have hsub : M.x - algebraMap k F b = algebraMap k F u * f :=
    sub_eq_iff_eq_add.mpr hx
  have hne : algebraMap k F u * f ≠ 0 := hsub ▸ M.shift_ne b
  have hf := right_ne_zero_of_mul hne
  have hval (P : valuationSubringInProof k F) :
      P.valuationIdentity (M.x - algebraMap k F b) = P.valuationIdentity f := by
    rw [hsub, P.orderIdentity_2 (left_ne_zero_of_mul hne) hf, P.algebraMapEqZero, zero_add]
  refine exact_pole hf ?_ ?_
  · rw [← hval, shiftPole _ (show M.q.valuationIdentity M.x < 0 by rw [M.pole]; decide),
      M.pole]
  · intro P hP
    rw [← hval]
    exact regularShift P (M.regular P hP) b

variable [Algebra k[X] F]

theorem x_integral (hev : ∀ p, algebraMap k[X] F p = aeval a p)
    (hp : M.q.valuationIdentity a < 0) : IsIntegral k[X] M.x :=
  integral_of_rr hev hp M.x_purePole.mem

theorem y_integral (hev : ∀ p, algebraMap k[X] F p = aeval a p)
    (hp : M.q.valuationIdentity a < 0) : IsIntegral k[X] M.y :=
  integral_of_rr hev hp M.y_purePole.mem

theorem affine_integral {u b : k} (hev : ∀ p, algebraMap k[X] F p = aeval a p)
    (hp : M.q.valuationIdentity a < 0)
    (hx : M.x = algebraMap k F u * f + algebraMap k F b) : IsIntegral k[X] f :=
  integral_of_rr hev hp (M.affine_purePole hx).mem

end Mark

theorem existsIntegralMark [CharZero k] [Algebra k[X] F]
    (hg : genusImpl k F = 1) (ht : Transcendental k a)
    (hev : ∀ p, algebraMap k[X] F p = aeval a p) :
    ∃ M : Mark k F, M.q.valuationIdentity a < 0 ∧
      IsIntegral k[X] M.x ∧ IsIntegral k[X] M.y := by
  obtain ⟨q,hq⟩ := exists_projection_pole ht
  obtain ⟨M,rfl⟩ := existsMark hg q
  exact ⟨M,hq,M.x_integral hev hq,M.y_integral hev hq⟩

#print axioms Mark.affine_integral
#print axioms existsIntegralMark
end
end Buchi.S4
