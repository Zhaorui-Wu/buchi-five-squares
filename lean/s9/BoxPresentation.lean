import GenericPole
import NoPoleRows
import BoxPole

namespace Buchi.S9.Reduction.System
open IsLocalRing
noncomputable section
variable {ι σ τ k J L F : Type} [Field k] [Fintype ι] [DecidableEq ι] [Fintype J]
    [Field L] [Field F] [Algebra L F] [Infinite F]
    {a v r : ι → ℕ} {w : σ → ℕ} {P D : ℕ} {I : Ideal (MvPolynomial σ k)}
    {H : MvPolynomial σ k} {S : Set σ}
    {φ : MvPolynomial σ k →+* MvPolynomial τ F}

variable (s : System a v r w P D I)

def rowAt {K : Type} [Field K] (V : ValuationSubring K) (i : F →+* V)
    (M : Option ι × J → F) (U : J → MvPolynomial ι L) (y : ι → K) (l : Option ι) : K :=
  ∑ j, (i (M (l,j)) : K) * MvPolynomial.eval₂Hom
    (V.subtype.comp (i.comp (algebraMap L F))) y (U j)

/-- These are evaluation identities for all points, not a claim about
    the existence or nonexistence of a zero. -/
def Presents (φ : MvPolynomial σ k →+* MvPolynomial τ F)
    (M : Option ι × J → F) (U : J → MvPolynomial ι L) : Prop :=
  ∀ {K : Type} [Field K] (V : ValuationSubring K) (i : F →+* V)
    (t : V), t ≠ 0 → ∀ (z : τ → V) (x : ι → K),
    ∃ (y : ι → K) (B : ι → Finset (ι → ℕ)) (c : ι → (ι → ℕ) → K),
      (∀ j, ∀ b ∈ B j, c j b ∈ V) ∧
      (∀ j, ∀ b ∈ B j, W v b < v j) ∧
      (∀ j, y j = x j + ∑ b ∈ B j, c j b * ∏ l, x l ^ b l) ∧
      (∑ b ∈ s.U, boxAtPole φ V i t z (s.A b) * ∏ l, x l ^ b l) =
        rowAt V i M U y none ∧
      (∀ j, (∑ b ∈ s.T j, boxAtPole φ V i t z (s.F j b) * ∏ l, x l ^ b l) =
        -(t : K)⁻¹ * rowAt V i M U y (some j))

omit [DecidableEq ι] [Infinite F] in
theorem avoid_of_presentation {M : Option ι × J → F} {U : J → MvPolynomial ι L}
    (hM : AlgebraicIndependent L M) (hu : Ideal.span (Set.range U) = ⊤)
    (B : ℕ) (ha : ∀ j, 0 < a j) (hd : ∀ j, a j * v j = B)
    (hp : s.Presents φ M U)
    {K : Type} [Field K] {V : ValuationSubring K} {i : F →+* V} {t : V}
    (ht : t ≠ 0) (hμ : t ∈ maximalIdeal V) : s.Avoid φ V i t := by
  rintro z ⟨x,hx,h0⟩
  obtain ⟨y,T,c,hc,hw,hy,hz,hr⟩ := hp V i t ht z x
  let _ := (i.comp (algebraMap L F)).toAlgebra
  let _ := (V.subtype.comp (i.comp (algebraMap L F))).toAlgebra
  have : IsScalarTower L V K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : AlgebraicIndependent L (residue V ∘ (i ∘ M)) := independent_residue hM V i
  apply no_pole_rows V t hμ (i ∘ M) hi U hu a v B ha hd x y T c hc hw hy
  constructor
  · rw [hz] at h0
    exact h0
  · intro j
    change rowAt V i M U y (some j) = _
    rw [hx j,hr]
    have ht' : (t : K) ≠ 0 := fun h => ht (Subtype.ext h)
    rw [← mul_assoc,neg_mul_neg, mul_inv_cancel₀ ht',one_mul]

theorem scalar_of_presentation {M : Option ι × J → F} {U : J → MvPolynomial ι L}
    (ch : Chart H S φ)
    (hM : AlgebraicIndependent L M) (hu : Ideal.span (Set.range U) = ⊤)
    (B : ℕ) (ha : ∀ j, 0 < a j) (hd : ∀ j, a j * v j = B)
    (hp : s.Presents φ M U) : s.Scalar H S := by
  obtain ⟨K,_,_,V,i,t,ht,hμ⟩ := exists_pole F
  exact s.scalar_of_avoid ch ht hμ
    (s.avoid_of_presentation hM hu B ha hd hp (i := i) ht hμ)

#print axioms scalar_of_presentation
end
end Buchi.S9.Reduction.System
