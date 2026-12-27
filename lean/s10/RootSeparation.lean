import FirstCurve
import WittJet

open Polynomial Buchi.S9
namespace Buchi.S10
variable {k L : Type} [Field k] [Field L]

/-- A generic root cannot occur on a different prime plane curve. The
constant-slot retraction descends divisibility without any degree condition. -/
theorem root_separation (ρ : Slots k 21 →+* L) (F : k[X][X]) (hf : Prime F)
    (hd : 0 < F.natDegree) (y : L)
    (hk : ∀ b : (Slots k 21)[X], eval₂RingHom ρ y b = 0 ↔ F.map MvPolynomial.C ∣ b)
    (G : k[X][X]) (hg : Prime G) (hy : eval₂RingHom ρ y (G.map MvPolynomial.C) = 0) :
    Associated F G := by
  clear hd
  let π : (Slots k 21)[X] →+* k[X][X] := mapRingHom MvPolynomial.constantCoeff
  have he (P : k[X][X]) : π (P.map MvPolynomial.C) = P := by
    ext i
    simp [π]
  exact hf.associated_of_dvd hg (by simpa only [he] using map_dvd π ((hk _).mp hy))

/-- Below the characteristic the derivative is nonzero. A vanishing
value would force the whole polynomial to divide its derivative. -/
theorem root_simple (p : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : Slots k 21 →+* L) (F : k[X][X]) (hd : 0 < F.natDegree)
    (hp : F.natDegree < p) (y : L)
    (hk : ∀ b : (Slots k 21)[X], eval₂RingHom ρ y b = 0 ↔ F.map MvPolynomial.C ∣ b) :
    eval₂RingHom ρ y (derivative (F.map MvPolynomial.C)) ≠ 0 := by
  intro hz
  exact first_curve_derivative (σ := Fin 21) p F hd hp
    (dvd_derivative_iff.mp ((hk _).mp hz))

#print axioms root_separation
#print axioms root_simple
end Buchi.S10
