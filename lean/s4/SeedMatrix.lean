import SpecializeTracePower

namespace Buchi.S4
noncomputable section

variable {A : Type} [CommRing A] {n : ℕ}

/-- Multiplication by the common discriminant of the two sections. -/
def seedG (p : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  (planeGram p).det • (1 : Matrix (Fin n) (Fin n) A)

/-- The six columns ordered as X³, XY, X², Y, X, 1, after multiplying
    by the cube of the common denominator. -/
def seedW (p N₂ N₃ : Fin n → A) : Fin 6 → Matrix (Fin n) (Fin n) A :=
  let M := planeNumerator p N₂
  let N := planeNumerator p N₃
  let G := seedG p
  ![M*M*M, M*N*G, M*M*G, N*G*G, M*G*G, G*G*G]

/-- The seventh column, corresponding to Y². -/
def seedV (p _N₂ N₃ : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  let N := planeNumerator p N₃
  N*N*seedG p

end
end Buchi.S4
