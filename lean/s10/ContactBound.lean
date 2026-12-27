import ContactNumbers
import FiniteEliminant

open MvPolynomial
namespace Buchi.S10
variable {k Q F : Type} [Field k] [Fintype Q] [Fintype F]
local notation "R" => MvPolynomial (Fin 22) k

/-- Specialize (10.1) to the two systems of weights used in §10.2. -/
theorem contact_bound [IsAlgClosed k] (p : ℕ) (hp : 0 < p)
    (f : F → R) (hf : ∀ j, f j ∈ globalB k (bWt p) (d*p^21))
    (e : Q → R ≃ₐ[k] R)
    (hE : ∀ q i, (e q).symm (X i) ∈ globalB k (bWt p) (bWt p i))
    (contact : ∀ q j, f j ∈ jetIdeal (cWt p) (e q) (s*p^21))
    (a : Q → k) (ha : Function.Injective a)
    (center : ∀ q, constantCoeff (e q (X 0 - C (a q))) = 0)
    (hproj : ((fun v : Fin 22 → k => v 0) '' zeroLocus k (Ideal.span (Set.range f))).Finite) :
    Fintype.card Q ≤ 3002700430423764826139892154305384059 := by
  obtain ⟨g,hg,hi⟩ := finite_eliminant (Ideal.span (Set.range f)) (X 0) (by simpa using hproj)
  apply contact_number p hp
  simpa only [Fintype.card_fin] using weighted_bound (bWt p) (cWt p)
    (b_pos p hp) (c_pos p hp) _ _ (Nat.mul_pos check.1 (pow_pos hp 21))
    (contact_slope p) f hf e hE contact (X 0) a ha center g hg hi

#print axioms contact_bound
end Buchi.S10
