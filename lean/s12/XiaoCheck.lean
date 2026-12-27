import XiaoAtoms
import XiaoIntegral
import XiaoInterpolation
import XiaoFactors
import XiaoLabels
import XiaoWords

/-! Checks of the displayed algebra in the appendix (Xiao v3).
This target is independent of the height theorem. It does not import or
make a claim about a different proof of either of Xiao's propositions. -/
open Buchi.Xiao
#print axioms recover_atoms
#print axioms free_atom_count
#print axioms Defect.quartet_ratio
#print axioms Defect.quartet_moments
#print axioms Defect.omitted_one
#print axioms Params.corrected_kernel
#print axioms Params.corrected_rank
#print axioms Params.corrected_minor
#print axioms Params.corrected_delete
#print axioms Params.corrected_integral
#print axioms Factors.rank_on_atoms
#print axioms Params.singleton_kernel
#print axioms Params.singleton_rank
#print axioms Params.numeric_rank
#print axioms minor01579
#print axioms minor45679
#print axioms minor03579
#print axioms minor01579_imp
#print axioms Defect.defect_formula
#print axioms Defect.numbered
#print axioms Defect.positive_terms
