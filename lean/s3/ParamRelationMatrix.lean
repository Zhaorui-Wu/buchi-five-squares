import SpecializeTracePower
import WindowMassBasic

open MvPolynomial Buchi.S4 Buchi.S2
namespace Buchi.S3.Param
noncomputable section
variable {n : ℕ}

def scaledInt (A : ℤ) (q : Fin n → Polynomial ℤ) (i : Fin n) : Polynomial ℤ :=
  Polynomial.C (A^(n-i.val-1)) * q i

def relationMatrix (A : ℤ) (q : Fin n → Polynomial ℤ) (d : ℕ)
    (R : MvPolynomial (Fin 2) ℤ) : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  ∑ e ∈ R.support,
    (Polynomial.C (R.coeff e * A^(d-e 0)) * Polynomial.X^(e 1)) •
      ((planeCompanion (scaledInt A q))^(e 0))

end
end Buchi.S3.Param
