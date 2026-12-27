import BoxBase
import BoxUnit
import BoundedRoot

/-! §9. Select a scalar coefficient of a box determinant after reduction
to the generic point. The degree in t may drop under that reduction. -/
namespace Buchi.S9

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K]
  {a v : ι → ℕ} {T : ι → Finset (ι → ℕ)} {T₀ : Finset (ι → ℕ)}

/-- Specialize the recurrences themselves. There is no need to construct
another normal form over the field or prove a base-change theorem for it. -/
theorem box_map_det_ne_zero {R : Type*} [CommRing R]
    {F : ι → (ι → ℕ) → R} {F₀ : (ι → ℕ) → R}
    (N : (ι → ℕ) → Box a → R) (M : Matrix (Box a) (Box a) R)
    (hwt : ∀ j, ∀ b ∈ T j, W v b < v j * a j)
    (hb : ∀ x y : Box a, N (fun j => (x j).val) y = if x = y then 1 else 0)
    (hr : ∀ j e y, N (e + Pi.single j (a j)) y = ∑ b ∈ T j, F j b * N (e+b) y)
    (hm : ∀ y x, M y x = ∑ b ∈ T₀, F₀ b * N ((fun j => (x j).val) + b) y)
    (ψ : R →+* K)
    (hno : ¬ ∃ x : ι → K, (∀ j, x j ^ a j = ∑ b ∈ T j, ψ (F j b) * ∏ l, x l ^ b l) ∧
      (∑ b ∈ T₀, ψ (F₀ b) * ∏ l, x l ^ b l) = 0) : ψ M.det ≠ 0 := by
  rw [ψ.map_det]
  refine box_det_ne_zero (v := v) (T := T) (T₀ := T₀)
    (F := fun j b => ψ (F j b)) (F₀ := fun b => ψ (F₀ b))
    (fun e y => ψ (N e y)) _ hwt ?_ ?_ ?_ hno
  · intro x y
    simp [hb, apply_ite ψ]
  · intro j e y
    rw [hr, map_sum]
    simp only [map_mul]
  · intro y x
    change ψ (M y x) = _
    rw [hm, map_sum]
    simp only [map_mul]

variable {σ τ k L : Type*} [Field k] [Field L]

/-- Reduce coefficients by φ, then evaluate the free coordinates at a
bounded point z and the deformation variable at the pole 1/u. -/
noncomputable def boxAtPole (φ : MvPolynomial σ k →+* MvPolynomial τ L)
    (V : ValuationSubring K) (i : L →+* V) (u : V) (z : τ → V) :
    Polynomial (MvPolynomial σ k) →+* K :=
  (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (V.subtype.comp i)
    (fun j => (z j : K))) (u : K)⁻¹).comp (Polynomial.mapRingHom φ)

variable [Infinite L]
  {F : ι → (ι → ℕ) → Polynomial (MvPolynomial σ k)}
  {F₀ : (ι → ℕ) → Polynomial (MvPolynomial σ k)}

/-- Under the no-common-root condition at all bounded points, an original
determinant coefficient becomes a nonzero scalar after φ. Choose the
actual top index after φ, not the top index of the unreduced determinant. -/
theorem box_scalar_coeff
    (N : (ι → ℕ) → Box a → Polynomial (MvPolynomial σ k))
    (M : Matrix (Box a) (Box a) (Polynomial (MvPolynomial σ k)))
    (hwt : ∀ j, ∀ b ∈ T j, W v b < v j * a j)
    (hb : ∀ x y : Box a, N (fun j => (x j).val) y = if x = y then 1 else 0)
    (hr : ∀ j e y, N (e + Pi.single j (a j)) y = ∑ b ∈ T j, F j b * N (e+b) y)
    (hm : ∀ y x, M y x = ∑ b ∈ T₀, F₀ b * N ((fun j => (x j).val) + b) y)
    (φ : MvPolynomial σ k →+* MvPolynomial τ L)
    (V : ValuationSubring K) (i : L →+* V) (u : V) (hu : u ≠ 0)
    (hμ : u ∈ IsLocalRing.maximalIdeal V)
    (hno : ∀ z : τ → V, ¬ ∃ x : ι → K,
      (∀ j, x j ^ a j = ∑ b ∈ T j, boxAtPole φ V i u z (F j b) * ∏ l, x l ^ b l) ∧
      (∑ b ∈ T₀, boxAtPole φ V i u z (F₀ b) * ∏ l, x l ^ b l) = 0) :
    ∃ (n : ℕ) (c : L), φ (M.det.coeff n) = MvPolynomial.C c ∧ c ≠ 0 := by
  obtain ⟨c,hc,he⟩ := leadingScalarAtPole V i u hu hμ (M.det.map φ)
    (fun z => box_map_det_ne_zero N M hwt hb hr hm (boxAtPole φ V i u z) (hno z))
  refine ⟨(M.det.map φ).natDegree, c, ?_, hc⟩
  rw [← Polynomial.coeff_map]
  exact he

#print axioms box_scalar_coeff
end Buchi.S9
