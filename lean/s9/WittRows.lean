import WittTriangular
import BoxPresentation

open MvPolynomial
namespace Buchi.S9.Reduction.System
noncomputable section
variable {m : ℕ} {σ τ k J L F : Type} [Field k] [Fintype J]
    [Field L] [Field F] [Algebra L F]
    {a v r : Fin m → ℕ} {w : σ → ℕ} {P D : ℕ} {I : Ideal (MvPolynomial σ k)}
    {φ : MvPolynomial σ k →+* MvPolynomial τ F}
    {M : Option (Fin m) × J → F} {U : J → MvPolynomial (Fin m) L}
variable (s : System a v r w P D I) (p : ℕ) [Fact p.Prime]

/-- The two polynomial identities that describe the deformation.
    t and the coordinates are arbitrary; no valued points, inequalities,
    or assertions about common solutions occur in these data. -/
def WittRows (φ : MvPolynomial σ k →+* MvPolynomial τ F)
    (M : Option (Fin m) × J → F) (U : J → MvPolynomial (Fin m) L)
    (ρ : Fin m → τ) : Prop :=
  ∀ {K : Type} [Field K] (g : F →+* K) (t : K) (z : τ → K) (x : Fin m → K),
    let y := fun j : Fin m =>
      (positiveWitt p (z ∘ ρ) + positiveWitt p x).coeff (j.val+1)
    let e := (Polynomial.eval₂RingHom (eval₂Hom g z) t).comp (Polynomial.mapRingHom φ)
    let H := fun l => ∑ j, g (M (l,j)) * eval₂Hom (g.comp (algebraMap L F)) y (U j)
    (∑ b ∈ s.U, e (s.A b) * ∏ l, x l ^ b l) = H none ∧
    ∀ j, (∑ b ∈ s.T j, e (s.F j b) * ∏ l, x l ^ b l) = -t * H (some j)

theorem of_witt_rows {ρ : Fin m → τ} (d : Fin m → ℕ)
    (hd : Monotone d) (hp : ∀ j, 0 < d j) (hv : ∀ j, v j = d j * p ^ (j.val+1))
    (h : s.WittRows p φ M U ρ) : s.Presents φ M U := by
  intro K inst V i t _ z x
  let y := fun j : Fin m =>
    (positiveWitt p (fun l => (z (ρ l) : K)) + positiveWitt p x).coeff (j.val+1)
  obtain ⟨B,c,hc,hw,hy⟩ := witt_triangular p V (z ∘ ρ) x d hd hp
  refine ⟨y,B,c,hc,?_,hy,?_⟩
  · rw [funext hv]
    exact hw
  · exact h (V.subtype.comp i) (t : K)⁻¹ (fun j => (z j : K)) x

#print axioms of_witt_rows
end
end Buchi.S9.Reduction.System
