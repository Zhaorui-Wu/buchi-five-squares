import RankRows
import HermiteBlocks

open Module LinearMap Polynomial
namespace Buchi.S6

variable {K V W X Y Z : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- Apply the block minor inside any finite-dimensional row image,
without assuming the ambient coefficient space finite or the image full.
Use the common low-row range or the mixed map's image on A as R. -/
theorem blockRank_in {ι B : Type} [Fintype ι] [Fintype B] [LinearOrder B]
    (R : Submodule K V) [FiniteDimensional K R]
    (cap : B → ℕ) (r : B → ι → ℕ) (c : B → ι → K)
    (hc : ∀ b, Function.Injective (c b))
    (T : (∀ b, Fin (min (cap b) (∑ i, r b i)) → K) →ₗ[K] V)
    (hr : ∀ x, T x ∈ R)
    (diag : ∀ f, T f = 0 → ∀ b, (∀ a, a < b → f a = 0) →
       ∀ i, ∀ j < r b i, (taylor (c b i)
        ((degreeLTEquiv K _).symm (f b) : K[X])).coeff j = 0) :
    (∑ b, min (cap b) (∑ i, r b i)) ≤ finrank K R := by
  have h := blockRank cap r c hc (T.codRestrict R hr)
    (fun f hf => diag f (congrArg Subtype.val hf))
  exact h.trans (Submodule.finrank_le _)

variable [FiniteDimensional K V] {n : ℕ}

/-- Both rounds of §6, with the numerical count and an arbitrary final
constraint kept separate. The rows H witness the first overlap; the
combined rows lo and sq bound the true second-round image at each mark. -/
theorem rows_witness {Y₀ : Type} [AddCommGroup Y₀] [Module K Y₀]
    (L : Fin n → V →ₗ[K] X) (T : Fin n → V →ₗ[K] W)
    (A : Fin n → Submodule K W) [∀ i, FiniteDimensional K (A i)]
    (H : ∀ i : Fin n, {j : Fin n // j < i} → V →ₗ[K] Y₀)
    (lo : ∀ i : Fin n, {j : Fin n // j ≠ i} → W →ₗ[K] Y)
    (sq : ∀ i : Fin n, {j : Fin n // j < i} → W →ₗ[K] Z)
    (hleft : ∀ i j x, L i x = 0 → H i j x = 0)
    (hright : ∀ i j x, L j.val x = 0 → H i j x = 0)
    (hA : ∀ i x, (∀ j, L j x = 0) → T i x ∈ A i)
    (hlo : ∀ i j x, L j.val x = 0 → lo i j (T i x) = 0)
    (hsq : ∀ i j x, T j.val x = 0 → sq i j (T i x) = 0)
    (low saved cut cost : Fin n → ℕ)
    (hl : ∀ i, finrank K (range (L i)) ≤ low i)
    (hs : ∀ i, saved i ≤ finrank K (range (LinearMap.pi (H i))))
    (hr : ∀ i, cut i ≤ finrank K ((A i).map (mixedRows i (lo i) (sq i))))
    (hc : ∀ i, finrank K (A i) ≤ cut i + cost i)
    (P : Submodule K V) (extra : ℕ) (hp : codim P ≤ extra)
    (hgap : (∑ i, low i) + (∑ i, cost i) + extra < finrank K V + ∑ i, saved i) :
    ∃ x : V, x ≠ 0 ∧ (∀ i, L i x = 0) ∧ (∀ i, T i x = 0) ∧ x ∈ P := by
  let U := fun i => ker (L i)
  refine rank_witness_extra U (fun i => ker (T i)) low saved cost
    (fun i => low_cap (L i) _ (hl i)) ?_ ?_ P extra hp hgap
  · intro i
    exact low_rows U i (H i) (hleft i) (hright i) _ (hs i)
  · intro i
    exact contact_rows U T i (A i) (lo i) (sq i) (hA i) (hlo i) (hsq i)
      (cut i) (cost i) (hr i) (hc i)

end Buchi.S6
