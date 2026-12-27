import LatticeSplit

open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6
noncomputable section

/-- Second-vector energy strictly separates the off-diagonal slots. -/
def triWeight (p : ℕ) (v : XY) : ℕ := if v.1.1 = 0 then 0 else v.1.2^2 * p^v.1.2

def triDeg (p : ℕ) : (XY →₀ ℕ) →+ ℕ := Finsupp.weight (triWeight p)

end
end Buchi.S6
