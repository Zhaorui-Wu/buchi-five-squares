import Homogenize06

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section

/-- The cleared transfer of the I-th affine increment monomial. The
homogeneous chart is translated by the three universal increment vectors. -/
def transferPoly (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]
    (z : WittVector p S) (x : Pt p (Fin 2) S) (N : ℕ) (I : XY →₀ ℕ) :
    MvPolynomial Pos S :=
  let U := aevalIdentity p (depInProof 3 22) S
  (WittVector.map C z + U 2).coeff 0 ^ (N - Finsupp.weight (clearing p) I) *
    ∏ v ∈ I.support, slotNumer (WittVector.map C z + U 2)
      (U v.1.1.castSucc - U 2 * WittVector.map C (x v.1.1)) v.1.2 ^ I v

end
end Arithmetic.WittCoordinateVanishing.Buchi06
