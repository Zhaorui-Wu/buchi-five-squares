import CountRoots
import Projection
import Small

open scoped Polynomial
open MvPolynomial Buchi.S9
namespace Buchi.S10
variable {k L J : Type} [Field k] [Field L] [IsAlgClosed L] [Fintype J]
variable (p : ℕ) [Fact p.Prime]
local notation "P" => p^21

theorem sum_from_axis [CharP k p] (ρ : Slots k 21 →+* L) (hρ : Function.Injective ρ) (f : MvPolynomial (Increments 21) k)
    (hr : ∀ u ∈ f.support, Finsupp.weight (rawWt p) u ≤ 2*A*P)
    (he : ∀ u ∈ f.support, 1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A*P)
    (G : (Slots k 21)[X]) (hg0 : G ≠ 0)
    (hgmem : MvPolynomial.C G ∈ Ideal.span (rawFamily p f (42*BuchiS8.delta₀*P)))
    (C : J → k[X][X]) (hf : ∀ j, Prime (C j)) (hd : ∀ j, 0 < (C j).natDegree)
    (hp : ∀ j, (C j).natDegree < p) (hs : ∀ i j, Associated (C i) (C j) → i = j)
    (hg : ∀ j, ∃ (E : Type) (_ : Field E) (r : (Slots k 21)[X] →+* E),
      (∀ b, r b = 0 ↔ (C j).map MvPolynomial.C ∣ b) ∧
      (∀ e : E, ∃ b c, r c ≠ 0 ∧ e = r b / r c) ∧
      ∃ y : Fin 21 → AlgebraicClosure E, ∀ i : Increments 21 →₀ ℕ,
        wt p i ≤ 3*(a-reserve9-100)*P →
        MvPolynomial.eval₂Hom (algebraMap E (AlgebraicClosure E)) y (affineRows p f r i) = 0) :
    ∑ j, (C j).natDegree ≤ 3002700430423764826139892154305384059 := by
  classical
  let I := small (rawWt (m := 21) p) (42*BuchiS8.delta₀*P)
  let : Finite I := small_finite _ (fun i => pow_pos (Fact.out : p.Prime).pos _) _
  let : Fintype I := Fintype.ofFinite I
  let rows : I → PairSlots k 21 := fun i => (pairShift k 21 p f).coeff i.val
  have hrows (i : I) : rows i ∈ rawFamily p f (42*BuchiS8.delta₀*P) :=
    ⟨i.val,i.property,rfl⟩
  have e : rawFamily p f (42*BuchiS8.delta₀*P) = Set.range rows := by
    ext g
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact hrows i
  rw [e] at hgmem
  refine sum_degrees p ρ hρ f hr he rows hrows ?_ C hf hd hp hs hg
  simpa only [← Set.range_comp, Function.comp_def] using
    finite_projection ρ hρ (Set.range rows) G hg0 hgmem

#print axioms sum_from_axis
end Buchi.S10
