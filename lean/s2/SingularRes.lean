import SingularF

/-! §2: elimination of x at a singular point. Work over the fraction
field of ℤ[z] only to prove separability. The resultant and its
specialization remain over ℤ[z], including when a leading term drops. -/

open Polynomial
noncomputable section
namespace Buchi.S2
local notation "B" => MvPolynomial (Fin 2) ℤ

theorem singularF_derivative (F : B) :
    (singularF F).derivative = singularF (MvPolynomial.pderiv 0 F) := by
  unfold singularF
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have h : MvPolynomial.C a = (a:B) := by simp
    rw [h, map_intCast, derivative_intCast]
  | add P Q hp hq => rw [_root_.map_add, _root_.map_add, hp, hq, _root_.map_add, _root_.map_add]
  | mul_X P i hp =>
    rw [_root_.map_mul, derivative_mul, hp, MvPolynomial.pderiv_mul, _root_.map_add,
      _root_.map_mul, _root_.map_mul]
    suffices (singularEquiv (MvPolynomial.X i)).derivative =
        singularEquiv (MvPolynomial.pderiv 0 (MvPolynomial.X i)) by rw [this]
    change (singularF (MvPolynomial.X i)).derivative = _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [singularF_X_zero, derivative_X, MvPolynomial.pderiv_X_self, map_one]
    · rw [singularF_X_one, derivative_C, MvPolynomial.pderiv_X_of_ne (by decide), map_zero]

theorem derivative_resultant_ne_zero {f : Polynomial (Polynomial ℤ)}
    (hi : Irreducible f) (hd : 0 < f.natDegree) :
    f.resultant f.derivative f.natDegree f.derivative.natDegree ≠ 0 := by
  let K := FractionRing ℤ[X]
  let φ := algebraMap ℤ[X] K
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have h : Irreducible (f.map φ) :=
    ((hi.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map).mp hi
  have hr := resultant_ne_zero (f.map φ) (f.map φ).derivative h.separable
  rw [derivative_map, natDegree_map_eq_of_injective hφ,
    natDegree_map_eq_of_injective hφ, resultant_map_map] at hr
  exact fun he => hr ((congrArg φ he).trans (map_zero _))

theorem derivative_resultant_zero {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : S) {f : R[X]} (hd : 0 < f.natDegree)
    (he : eval₂ φ x f = 0) (hx : eval₂ φ x f.derivative = 0) :
    φ (f.resultant f.derivative f.natDegree f.derivative.natDegree) = 0 := by
  obtain ⟨p,q,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (.inl hd.ne')
  have hm := congrArg (eval₂ φ x) h
  simpa only [eval₂_add, eval₂_mul, eval₂_C, he, hx, zero_mul, zero_add] using hm.symm

def singularRes (F : B) : ℤ[X] := (singularF F).resultant (singularF F).derivative

variable {F : B}

theorem singularRes_ne_zero (hi : Irreducible F) (hd : 0 < F.degreeOf 0) :
    singularRes F ≠ 0 := by
  apply derivative_resultant_ne_zero
  · exact hi.map singularEquiv
  · rwa [singularF_natDegree]

theorem singularRes_zero {x z : ℤ} (hd : 0 < F.degreeOf 0)
    (he : MvPolynomial.eval ![x,z] F = 0)
    (hx : MvPolynomial.eval ![x,z] (MvPolynomial.pderiv 0 F) = 0) :
    eval z (singularRes F) = 0 :=
  derivative_resultant_zero (evalRingHom z) x (f := singularF F)
    (by rwa [singularF_natDegree]) ((singularF_eval F x z).trans he)
    (by rw [singularF_derivative, singularF_eval, hx])

#print axioms singularF_derivative
#print axioms singularRes_ne_zero
#print axioms singularRes_zero
end Buchi.S2
