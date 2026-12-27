import SamplingGlobalLocal
import PlaceRatio

namespace Buchi.S4
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- One packet of weighted places. The product formula is used for the
determinant and the rational denominator, never for all algebraic numbers
on a single finite set. No hypothesis about heights of coefficient ratios. -/
theorem sample_places_of_formula {w : Fin (n^2+1) → k} {H : ℝ}
    {d : k} {q : ℚ} {ι : Type} (s : Finset ι)
    (v : ι → AbsoluteValue k ℝ) (a : ι → ℝ) (arch : ι → Bool)
    (ha : ∀ i ∈ s, arch i = true → ∀ z : ℤ, v i (z:k) = z.natAbs)
    (hu : ∀ i ∈ s, arch i = false → IsNonarchimedean (v i))
    (hn : ∀ i ∈ s, 0 ≤ a i)
    (hw : ∑ i ∈ s, a i * (if arch i then (1:ℝ) else 0) = 1)
    (hd : ∑ i ∈ s, a i * Real.log (v i d) = 0)
    (hq : ∑ i ∈ s, a i * Real.log (v i (q.den:k)) = 0)
    (B : ι → Fin (n^2+1) → ℝ)
    (hb : ∀ i ∈ s, ∀ j, 1 ≤ B i j ∧ v i (j.val:k) ≤ B i j ∧ v i (w j) ≤ B i j)
    (hr : ∀ j, ∑ i ∈ s, a i * Real.log (B i j) ≤ H) :
    Nonempty (SamplePlaces w H d q) :=
  ⟨⟨ι,s,v,a,arch,hn,hu,hw,hd,
    (rational_place_sum q s v a arch ha hu hw hq).le,B,hb,hr⟩⟩

#print axioms sample_places_of_formula
end Buchi.S4
