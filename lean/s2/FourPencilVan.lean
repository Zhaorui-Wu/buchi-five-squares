import FourPlaneProduct
import FourLocalDet

open PowerSeries
namespace Buchi.S2.FourKind
open FourBranch
noncomputable section
variable {K : Type} [Field K] {u v w A B D : K⟦X⟧} {a b c d : Bool}
  {h n k : ℕ} {F : Ternary K} {t : K}

theorem homogeneous_triple {R : Type} [CommRing R] [Algebra K R]
    (hf : F.IsHomogeneous k) (q : R) (v : Fin 3 → R) :
    MvPolynomial.aeval (fun i => q * v i) F = q^k * MvPolynomial.aeval v F := by
  rw [F.as_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    ← hf.degree_eq_sum_deg_support hs]
  ring

variable [CharZero K]

theorem pencil_van (he : inPencil 0 a b c d u v w = ![X^h * A,X^h * B,X^h * D])
    (hf : F.IsHomogeneous k) (hv : Van (MvPolynomial.aeval ![A,B+C t*D,D] F) n) :
    Van (MvPolynomial.aeval (inPencil (algebraMap K K⟦X⟧ t) a b c d u v w) F) (h*k+n) := by
  have hs : inPencil (algebraMap K K⟦X⟧ t) a b c d u v w =
      fun i => X^h * ![A,B+C t*D,D] i := by
    have hx := congrFun he 0
    have hy := congrFun he 1
    have hz := congrFun he 2
    simp [inPencil] at hx hy hz
    change inPencil (C t) _ _ _ _ _ _ _ = _
    funext i
    fin_cases i <;> simp [inPencil,hx,hy,hz] <;> ring
  rw [hs,homogeneous_triple hf,← pow_mul]
  exact Van.mul (by simp [Van]) hv

#print axioms pencil_van
end
end Buchi.S2.FourKind
