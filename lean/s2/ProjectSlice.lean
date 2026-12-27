import WindowMassBasic

open Polynomial
namespace Buchi.S2
noncomputable section

local notation "R" => MvPolynomial (Fin 2) ℤ
local notation "T" => MvPolynomial (Fin 3) ℤ
local notation "M" => MvPolynomial.X

/-- View a binary relation as a polynomial in y over ℤ[x,z]. -/
def sliceA (A : R) : R[X] := MvPolynomial.aeval ![C (M 0), X] A

/-- View a ternary relation as a polynomial in y over ℤ[x,z]. -/
def sliceV (V : T) : R[X] := MvPolynomial.aeval ![C (M 0), X, C (M 1)] V

section
variable {E : Type*} [CommRing E]

private theorem slice_eval {ι : Type} (P : MvPolynomial ι ℤ) (x y z : E)
    (f : ι → R[X]) (g : ι → E)
    (h : ∀ i, eval₂ (MvPolynomial.aeval ![x,z]).toRingHom y (f i) = g i) :
    eval₂ (MvPolynomial.aeval ![x,z]).toRingHom y (MvPolynomial.aeval f P) =
      MvPolynomial.aeval g P := by
  let ψ : R[X] →+* E := eval₂RingHom (MvPolynomial.aeval ![x,z]).toRingHom y
  change ψ (MvPolynomial.aeval f P) = _
  rw [MvPolynomial.map_aeval,MvPolynomial.aeval_eq_eval₂Hom,
    show ψ.comp (algebraMap ℤ R[X]) = algebraMap ℤ E by ext; simp,
    show (fun i => ψ (f i)) = g from funext h]

theorem sliceA_eval (A : R) (x y z : E) :
    eval₂ (MvPolynomial.aeval ![x,z]).toRingHom y (sliceA A) =
      MvPolynomial.aeval ![x,y] A := by
  unfold sliceA
  apply slice_eval
  intro i
  fin_cases i <;> simp

theorem sliceV_eval (V : T) (x y z : E) :
    eval₂ (MvPolynomial.aeval ![x,z]).toRingHom y (sliceV V) =
      MvPolynomial.aeval ![x,y,z] V := by
  unfold sliceV
  apply slice_eval
  intro i
  fin_cases i <;> simp

end

#print axioms sliceA_eval
#print axioms sliceV_eval
end
end Buchi.S2
