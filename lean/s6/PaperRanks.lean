import PaperCentres
open Module Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6.Lattice
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def lowBlocks := (arrays p).sigma fun a => Finset.range ⌈(10.83-X p a)*mesh p⌉₊
def squareBlocks := (arrays p).sigma fun a => Finset.range (gRows p a)

def firstCap (b : ↥(lowBlocks p)) : ℕ :=
  ⌊(54-X p b.val.1-Y p b.val.1)*mesh p-b.val.2⌋₊ + 1

def firstPrior (b : ↥(lowBlocks p)) : ℕ :=
  ⌈(10.83-Y p b.val.1)*mesh p⌉₊

def secondCap (b : ↥(squareBlocks p)) : ℕ := gCols p b.val.1 b.val.2

def secondOrd (b : ↥(squareBlocks p)) : ℕ :=
  min (secondCap p b) (ordinaryOrders 10.83 (mesh p) (Y p b.val.1))

def secondPrior (b : ↥(squareBlocks p)) : ℕ :=
  min (secondCap p b) (priorOrders 10.83 (0.801880*27) (mesh p) (Y p b.val.1))

variable {k E : Type} [Field k] [CharP k p] [AddCommGroup E] [Module k E]

theorem first_bound (hp : 4 < p) (R : Submodule k E) [FiniteDimensional k R] (i : Fin 5)
    (ht : TaylorMinor k R i (firstCap p) (fun _ => 0) (firstPrior p)) :
    savedCount p i ≤ finrank k R := by
  have hh := TaylorMinor.bound k p hp R i _ _ _ ht
  simp only [mul_zero, zero_add] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold savedCount stageSavings
  let F := fun b : (Σ _ : XY →₀ ℕ, ℕ) =>
    min (⌊(54 - X p b.1 - Y p b.1) * mesh p - b.2⌋₊ + 1)
      (i.val * ⌈(10.83 - Y p b.1) * mesh p⌉₊)
  symm
  refine (Finset.sum_attach (lowBlocks p) F).trans ?_
  exact Finset.sum_sigma _ _ F

theorem second_bound (hp : 4 < p) (R : Submodule k E) [FiniteDimensional k R] (i : Fin 5)
    (ht : TaylorMinor k R i (secondCap p) (secondOrd p) (secondPrior p)) :
    cutCount p i ≤ finrank k R := by
  refine le_trans (le_of_eq ?_) (TaylorMinor.bound k p hp R i _ _ _ ht)
  unfold cutCount
  let F := fun b : (Σ _ : XY →₀ ℕ, ℕ) => rowCut p i b.1 b.2
  symm
  refine (Finset.sum_attach (squareBlocks p) F).trans ?_
  exact Finset.sum_sigma _ _ F

#print axioms first_bound
#print axioms second_bound
end
end Buchi.S6.Lattice
