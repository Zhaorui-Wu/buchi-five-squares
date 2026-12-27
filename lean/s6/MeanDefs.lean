import MeanMargins
import TailTypes

namespace Buchi.S6.Mean
noncomputable section

def step (a b x y : ℝ) : ℝ := if a ≤ x ∧ b ≤ y then 1 else 0
def side (a b x y : ℝ) : ℝ := if x < a ∧ b ≤ y then 1 else 0

def emp {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ s, step (a i) (b i) x y

def empSide {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ s, side (a i) (b i) x y

end
end Buchi.S6.Mean
