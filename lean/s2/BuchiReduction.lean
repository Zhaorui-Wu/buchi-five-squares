import BuchiCut
import BranchLanding
import Consequences

/-! Complete reduction to the three arithmetic inputs. All other
hypotheses have been discharged on the original signed integer domain. -/
namespace Buchi
open S4.Window S5 S11.Source06

theorem S2.cutGeometry : S2.CutGeometry := by
  intro D _ _ _ _ b _ hs hn T P h hp
  exact h.landingCut hs hn hp

theorem height_from_arithmetic (primes : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement) :
    HeightBound (tower 216) :=
  S2.integer_height_of_landing primes abc mit S2.cutGeometry

theorem tower_ge_two (m : ℕ) : 2 ≤ tower m := by
  unfold tower
  exact le_self_pow₀ (by norm_num) (by positivity)

#print axioms S2.cutGeometry
#print axioms height_from_arithmetic
#print axioms tower_ge_two
end Buchi
