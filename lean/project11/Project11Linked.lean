import Statements.AbcInequalityRationalsProved
import Statements.MordellPlaneCurvesProved

/- This optional target requires the actual AAC proof modules. It does not
provide a fallback when only the two statements have been compiled. -/
namespace Buchi.Project11

theorem abc : AbcInequalityRationals.Statement :=
  AbcInequalityRationalsProof.theoremProved

theorem mordell : MordellPlaneCurves.Statement :=
  MordellPlaneCurvesProof.theoremProved

theorem applyBoth {P : Prop}
    (prove : AbcInequalityRationals.Statement → MordellPlaneCurves.Statement → P) : P :=
  prove abc mordell

#print axioms abc
#print axioms mordell
#print axioms applyBoth
end Buchi.Project11
