import ApplySeven

open Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section

abbrev Slot := Increments 21
abbrev Index := Slot →₀ ℕ

/-- The auxiliary order of §7 is distinct from the paper's charge. -/
def aux (p : ℕ) (i : Slot) : ℕ :=
  ((if i.1 then 22 else 23) - i.2.val) * rawWt p i

def q (p : ℕ) : Index →+ ℕ := Finsupp.weight (aux p)
def charge (p : ℕ) : Index →+ ℕ := Finsupp.weight (fun i : Slot => cost p i.1 i.2.val)

variable {S : Type} [CommRing S]

/-- A monomial of the normalized substitution is unitriangular with a
degree bound linear in the gap, and does not decrease the charge. -/
structure Normal (p : ℕ) (σ : S →+* S[X]) (i : Index) (f : MvPolynomial Slot S) : Prop where
  diag : f.coeff i = 1
  off : ∀ j ∈ f.support, j ≠ i → charge p i ≤ charge p j ∧ q p i < q p j ∧
    (σ (f.coeff j)).natDegree ≤ 1010 * (q p j - q p i)

end
end Buchi.S7
