import UniformLocal
import FourBranchImage
import P.NumberFieldHouses.PlaneModels.ValuationIdentityEqAlgebraMap

open AlgebraicFunctionFields.V
namespace Buchi.S2
open FourBranch
noncomputable section

variable {k D : Type} [Field k] [Field D] [Algebra k D]

def markValue (b : Fin 5 → D) (a : FourBranch.Mark) : D :=
  (if a.2 then -b a.1 else b a.1) - a.1.val

/-- One finite list includes every signed difference, including pairs not
used by the degree identity. -/
theorem branch_support (S : Dv k D) (b : Fin 5 → D) :
    ∃ T : Finset (valuationSubringInProof k D), S.support ⊆ T ∧
      ∀ d c : FourBranch.Mark, (natDegreeBound k (markValue b d - markValue b c)).support ⊆ T := by
  classical
  let U (d c : FourBranch.Mark) := (natDegreeBound k (markValue b d - markValue b c)).support
  refine ⟨S.support ∪ Finset.univ.biUnion (fun d => Finset.univ.biUnion (U d)),
    Finset.subset_union_left, ?_⟩
  intro d c p hp
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hp⟩⟩)

theorem branch_degree_support {X : Type} {T : Finset X} (S : X →₀ ℤ) (h : S.support ⊆ T) :
    ∑ p : ↥T, S p.val = S.degree := by
  rw [Finset.sum_coe_sort, Finsupp.degree_apply]
  exact (Finset.sum_subset h (fun _ _ hp => Finsupp.notMem_support_iff.mp hp)).symm

variable [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k D]

/-- Each pair contributes the same total multiplicity: the correction
is the degree of a principal divisor in the function field. -/
theorem branch_principal (S : Dv k D) (b : Fin 5 → D)
    {T : Finset (valuationSubringInProof k D)} (hS : S.support ⊆ T)
    (hT : ∀ d c : FourBranch.Mark, (natDegreeBound k (markValue b d - markValue b c)).support ⊆ T)
    (P : ↥T → FourBranch k) (hm : ∀ p, mult P p = S p.val)
    (hd : ∀ (p : ↥T) (d c : FourBranch.Mark), d.1 ≠ c.1 →
      ((P p).dist d c : ℤ) = S p.val + p.val.valuationIdentity (markValue b c - markValue b d)) :
    degree P = S.degree ∧ Degree P (degree P) := by
  have he : degree P = S.degree := by
    simp only [degree, hm]
    exact branch_degree_support S hS
  refine ⟨he, ?_⟩
  intro d c hdc
  have hsum := branch_degree_support _ (hT c d)
  rw [pderivLeTotalDegree] at hsum
  simp only [valuationIdentityIdentity_3] at hsum
  simp only [fun p => hd p d c hdc, Finset.sum_add_distrib, hsum,
    add_zero, branch_degree_support S hS, he]

#print axioms branch_support
#print axioms branch_principal
end
end Buchi.S2
