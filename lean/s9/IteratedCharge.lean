import FirstInput

open Polynomial
namespace Buchi.S9
noncomputable section
abbrev Both (m : ℕ) := Bool × Increments m
def bothCost {m : ℕ} (p : ℕ) (j : Both m) := cost p j.2.1 j.2.2.val

namespace Iterated
variable {R : Type} [CommRing R] {m : ℕ} (p : ℕ) [Fact p.Prime]
abbrev Dbl (R : Type) [CommRing R] (m : ℕ) := MvPolynomial (Both m) R

def vector (R : Type) [CommRing R] (m : ℕ) (l b : Bool) : WittVector p (Dbl R m) :=
  WittVector.mk p (fun j => if hj : j < m+1 then MvPolynomial.X (l,b,⟨j,hj⟩) else 0)

/-- The two sets of indeterminates are independent, but charged together. -/
def compose (R : Type) [CommRing R] (m : ℕ) :
    MvPolynomial (Increments m) R →+* Dbl R m :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    (vector p R m false i.1 + vector p R m true i.1).coeff i.2.val

theorem scale_vector (l b : Bool) :
    WittVector.map (slotScale C (bothCost p)) (vector p R m l b) =
      dilate p b (vector p R m l b) := by
  apply WittVector.ext
  intro j
  by_cases hj : j ≤ m <;>
    simp [slotScale,vector,dilate,hj,bothCost]

theorem scale_compose (g : MvPolynomial (Increments m) R) :
    slotScale C (bothCost p) (compose p R m g) =
      ∑ e ∈ g.support, C (MvPolynomial.C (g.coeff e)) *
        doubleMon p (vector p R m false) (vector p R m true) e := by
  let ψ : Dbl R m →+* (Dbl R m)[X] := slotScale C (bothCost p)
  conv_lhs => rw [g.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hv (i : Increments m) :
      ψ ((vector p R m false i.1 + vector p R m true i.1).coeff i.2.val) =
      (dilate p i.1 (vector p R m false i.1) +
        dilate p i.1 (vector p R m true i.1)).coeff i.2.val := by
    have h : WittVector.map ψ (vector p R m false i.1 + vector p R m true i.1) =
        dilate p i.1 (vector p R m false i.1) + dilate p i.1 (vector p R m true i.1) := by
      rw [map_add,scale_vector,scale_vector]
    exact congrArg (fun u => u.coeff i.2.val) h
  rw [compose,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  change ψ _ = _
  have hc (c : R) : ψ (MvPolynomial.C c) = C (MvPolynomial.C c) := by simp [ψ,slotScale]
  simp only [map_mul,map_prod,map_pow,hv,hc,doubleMon]

/-- Every low-charge coefficient after the second translation is in the
    original ideal. No assumption on the characteristic or the field. -/
theorem coeff_mem (g : MvPolynomial (Increments m) R) (I : Ideal R) (n : ℕ)
    (hg : ∀ i ∈ g.support, wt p i ≤ n → g.coeff i ∈ I)
    (b : Both m →₀ ℕ) (hb : Finsupp.weight (bothCost p) b ≤ n) :
    (compose p R m g).coeff b ∈ I := by
  let d := Finsupp.weight (bothCost p) b
  have he := slotScale_coeff C (bothCost p) (compose p R m g) b d
  rw [scale_compose, low_row p (vector p R m false) (vector p R m true)
    g.support (fun e => e) (fun i => MvPolynomial.C (g.coeff i)) d] at he
  rw [show Finsupp.weight (bothCost p) b = d from rfl, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,coeff_C_zero] at he
  rw [← he,MvPolynomial.coeff_sum]
  apply I.sum_mem
  intro i hi
  obtain ⟨hi,hw⟩ := Finset.mem_filter.mp hi
  rw [MvPolynomial.coeff_C_mul]
  exact I.mul_mem_right _ (hg i hi (hw.trans hb))

#print axioms coeff_mem
end Iterated
end
end Buchi.S9
