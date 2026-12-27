import UniformLocal

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S2
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D]

/-- The least common effective pole divisor of all five coordinates. -/
def branchDivisor (b : Fin 5 → D) : Dv AA D :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (natDegreeBound AA (b i))⁻

variable [submoduleInProof_4 AA D]

theorem branch_extremum (b : Fin 5 → D) (p : valuationSubringInProof AA D) :
    0 ≤ branchDivisor b p ∧
    (∀ i, -(branchDivisor b p) ≤ p.valuationIdentity (b i)) ∧
    (branchDivisor b p = 0 ∨ ∃ i, b i ≠ 0 ∧
      p.valuationIdentity (b i) = -(branchDivisor b p)) := by
  let f (i : Fin 5) := max (-p.valuationIdentity (b i)) 0
  have he : branchDivisor b p = Finset.univ.sup' Finset.univ_nonempty f := by
    refine (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
      (f := fun i => (natDegreeBound AA (b i))⁻) (fun A : Dv AA D => A p)
      (fun _ _ => rfl)).trans ?_
    simp only [Function.comp_def,negPart_def,Finsupp.sup_apply,Finsupp.neg_apply,
      Finsupp.zero_apply,valuationIdentityIdentity_3,f]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  have hi' : branchDivisor b p = max (-p.valuationIdentity (b i)) 0 := he.trans hi
  refine ⟨hi'.symm ▸ le_max_right _ _,?_,?_⟩
  · intro j
    have h : max (-p.valuationIdentity (b j)) 0 ≤ branchDivisor b p :=
      (Finset.le_sup' f (Finset.mem_univ j)).trans_eq he.symm
    omega
  · by_cases hz : branchDivisor b p = 0
    · exact Or.inl hz
    have hv : p.valuationIdentity (b i) < 0 := by omega
    refine Or.inr ⟨i,?_,by omega⟩
    intro h
    simp [h,valuationSubringInProof.valuationIdentity] at hv

theorem branch_positive (b : Fin 5 → D) (h : ∃ i, Transcendental AA (b i)) :
    0 < (branchDivisor b).degree := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨p,hp⟩ := S4.exists_projection_pole hi
  have hA : 0 ≤ branchDivisor b := fun q => (branch_extremum b q).1
  have hu := (branch_extremum b p).2.1 i
  exact lt_of_lt_of_le (by omega : 0 < branchDivisor b p) (S4.effective_order hA p)

#print axioms branch_extremum
#print axioms branch_positive
end Buchi.S2
