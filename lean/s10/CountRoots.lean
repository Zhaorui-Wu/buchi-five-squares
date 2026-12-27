import CountLifts
import TransferRoot
import RootCount
import RootSeparation
import GenericRoots

open scoped Polynomial
open MvPolynomial Buchi.S9
namespace Buchi.S10
variable {k L J F : Type} [Field k] [Field L] [IsAlgClosed L] [Fintype J] [Fintype F]
variable (p : ℕ) [Fact p.Prime]
local notation "P" => p^21

theorem sum_degrees [CharP k p] (ρ : Slots k 21 →+* L) (hρ : Function.Injective ρ) (f : MvPolynomial (Increments 21) k)
    (hr : ∀ u ∈ f.support, Finsupp.weight (rawWt p) u ≤ 2*A*P)
    (he : ∀ u ∈ f.support, 1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A*P)
    (rows : F → PairSlots k 21) (hrows : ∀ j, rows j ∈ rawFamily p f (42*BuchiS8.delta₀*P))
    (hproj : ((fun v : Fin 22 → L => v 0) ''
      zeroLocus L (Ideal.span (Set.range (fun j => specializeS ρ (rows j))))).Finite)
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
  let T := fun j => (genericPoly ρ (C j)).roots.toFinset
  let Q := Σ j, ↥(T j)
  have hv (q : Q) : ∃ v : Fin 22 → L, v 0 = q.2.val ∧ ∀ i : Increments 21 →₀ ℕ,
      wt p i ≤ 3*(a-reserve9-100)*P →
      eval v (specializeS ρ ((pairShift k 21 p f).coeff i)) = 0 := by
    obtain ⟨E,_,r,hr',hfrac,W,hW⟩ := hg q.1
    have hk := generic_kernel ρ hρ _ (hf q.1) (hd q.1) q.2.val
      (root_member ρ _ _ q.2.property)
    exact transfer_root p f r ρ q.2.val (fun b => (hr' b).trans (hk b).symm) hfrac _ W hW
  choose v h0 h using hv
  have ha : Function.Injective (fun q => v q 0) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    dsimp only at eq
    rw [h0, h0] at eq
    change x.val = y.val at eq
    have hy := root_member ρ (C j) y.val y.property
    rw [← eq] at hy
    have hk := generic_kernel ρ hρ _ (hf i) (hd i) x.val (root_member ρ _ _ x.property)
    have ij := hs i j (root_separation ρ _ (hf i) (hd i) x.val hk _ (hf j) hy)
    subst j
    rw [show x = y from Subtype.ext eq]
  refine le_trans ?_ (count_lifts p ρ f hr he rows hrows hproj v ha h)
  change _ ≤ Fintype.card (Σ j, ↥(T j))
  rw [Fintype.card_sigma]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_coe]
  exact (genericPoly_roots p ρ hρ _ (hf j) (hd j) (hp j)).symm

#print axioms sum_degrees
end Buchi.S10
