import TwoEliminations
import SecondPrime
import SecondCoeff
import SecondMix

open Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S9
noncomputable section

variable {k E J : Type} [Field k] [Field E] [Algebra k E] (p : ℕ) [Fact p.Prime]
local notation "R₉" => BuchiS8.R
local notation "P₉" => p ^ 21

abbrev SecondLow (p : ℕ) (J : Type) :=
  J × {b : Fin 21 →₀ ℕ // Finsupp.weight (rawSide p) b ≤ p^21}

structure SecondData (c : k[X][X]) (f : J → (Slots k 21)[X]) where
  H : SecondSlots k
  d : ℕ
  hH : Prime H
  hd : MvPolynomial.IsWeightedHomogeneous (secondWeight p) H d
  hF : flattenSecond k H = (curveStar P₉ c).map MvPolynomial.C
  ht : H ∈ MvPolynomial.supported k secondRetained
  hdR : d ≤ R₉ * P₉
  hz : ¬ MvPolynomial.X none ∣ H
  Q : J → MvPolynomial (Fin 21) (SecondSlots k)
  hq : ∀ j, ∀ b ∈ (Q j).support, ∀ i ∈ ((Q j).coeff b).support,
    Finsupp.weight (secondWeight p) i + Finsupp.weight (rawSide p) b = secondE * P₉
  hflat : ∀ j b, flattenSecond k ((Q j).coeff b) = secondVertical p (incVert b) (f j)

variable {p} {x v : E} {G : (Slots k 21)[X]} {c : k[X][X]}

theorem SecondJetInput.prepare (jets : SecondJetInput p x v G J)
    (hc : Prime (curveStar P₉ c))
    (dc : ∀ i ∈ c.support, (c.coeff i).natDegree + i ≤ R₉)
    (dg : (secondScale k p G).natDegree ≤ 5 * R₉ * P₉) :
    Nonempty (SecondData p c jets.lift) := by
  obtain ⟨H,hd,he⟩ := second_homogeneous p ((curveStar P₉ c).map MvPolynomial.C)
    (R₉*P₉) (planeLift_degree p c R₉ dc)
  obtain ⟨d,hdr,H',hh,hd',he',ht,hz,_⟩ := exists_second_prime p _ hc H _ hd he
  have hle : 5 * R₉ * P₉ ≤ secondE * P₉ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hq (j : J) : (secondScale k p (jets.lift j)).natDegree ≤ secondE * P₉ :=
    (jets.lift_degree _ dg j).trans
      ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hle))
  choose Q hg hQ using fun j => second_rows_exist p _ _ (hq j)
  exact ⟨⟨H',d,hh,hd',he',ht,hdr,hz,Q,hg,hQ⟩⟩

namespace SecondData
variable {f : J → (Slots k 21)[X]} (a : SecondData p c f)

def low (i : SecondLow p J) := (a.Q i.1).coeff i.2.val

theorem low_grade (i : SecondLow p J) :
    MvPolynomial.IsWeightedHomogeneous (secondWeight p) (a.low i)
      (secondE * P₉ - Finsupp.weight (rawSide p) i.2.val) := by
  intro b hb
  have h := MvPolynomial.mem_support_iff.mpr hb
  have hi : i.2.val ∈ (a.Q i.1).support :=
    MvPolynomial.mem_support_iff.mpr (MvPolynomial.support_nonempty.mp ⟨b,h⟩)
  exact Nat.eq_sub_of_add_eq (a.hq i.1 _ hi b h)

end SecondData
#print axioms SecondJetInput.prepare
end
end Buchi.S9
