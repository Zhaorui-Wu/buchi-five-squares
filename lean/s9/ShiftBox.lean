import WittRows

/-! Turn shifted polynomials into a box system, preserving their evaluations. -/
open MvPolynomial
namespace Buchi.S9.Reduction.System
noncomputable section

variable {m : ℕ} {σ k : Type} [Field k]
    {a v r : Fin m → ℕ} {w : σ → ℕ} {P D : ℕ} {I : Ideal (MvPolynomial σ k)}

private def exps (q : MvPolynomial (Fin m) (MvPolynomial σ k)) : Finset (Fin m → ℕ) :=
  q.support.map Finsupp.equivFunOnFinite.toEmbedding

private def atExp (q : MvPolynomial (Fin m) (MvPolynomial σ k)) (b : Fin m → ℕ) :=
  q.coeff (Finsupp.equivFunOnFinite.symm b)

private lemma atExp_map (q : MvPolynomial (Fin m) (MvPolynomial σ k)) (b : Fin m →₀ ℕ) :
    atExp q (Finsupp.equivFunOnFinite.toEmbedding b) = q.coeff b := by
  simp [atExp]

private lemma W_map (v : Fin m → ℕ) (b : Fin m →₀ ℕ) :
    W v (Finsupp.equivFunOnFinite.toEmbedding b) = Finsupp.weight v b := by
  rw [W, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm (v i) (b i)

private lemma grade_C {f : MvPolynomial σ k} {l h : ℕ}
    (hf : ∀ b ∈ f.support, Finsupp.weight w b + l = h) :
    Grade w (Polynomial.C f) l h := by
  intro j b hn
  rw [Polynomial.coeff_C] at hn
  split at hn
  · exact hf b (mem_support_iff.mpr hn)
  · simp at hn

private lemma grade_negX_C {f : MvPolynomial σ k} {l h : ℕ}
    (hf : ∀ b ∈ f.support, Finsupp.weight w b + l = h) :
    Grade w (-Polynomial.X * Polynomial.C f) l h := by
  intro j b hn
  erw [neg_mul (Polynomial.X : Entry σ k) (Polynomial.C f), Polynomial.coeff_neg,
    coeff_neg, neg_ne_zero] at hn
  cases j with
  | zero => simp at hn
  | succ j =>
    rw [Polynomial.coeff_X_mul] at hn
    exact grade_C hf j b hn

private lemma mem_C {f : MvPolynomial σ k} (hf : f ∈ I) (j : ℕ) :
    (Polynomial.C f).coeff j ∈ I := by
  rw [Polynomial.coeff_C]
  split
  · exact hf
  · exact I.zero_mem

private lemma mem_negX_C {f : MvPolynomial σ k} (hf : f ∈ I) (j : ℕ) :
    (-Polynomial.X * Polynomial.C f).coeff j ∈ I := by
  erw [neg_mul (Polynomial.X : Entry σ k) (Polynomial.C f), Polynomial.coeff_neg]
  apply I.neg_mem
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    exact mem_C hf j

variable (Q : Option (Fin m) → MvPolynomial (Fin m) (MvPolynomial σ k))
    (hlt : ∀ i, ∀ b ∈ (Q (some i)).support, Finsupp.weight v b < v i * a i)
    (hgrade : ∀ l, ∀ b ∈ (Q l).support, ∀ d ∈ ((Q l).coeff b).support,
      Finsupp.weight w d + Finsupp.weight v b = l.elim D (fun i => v i * a i))
    (hlow : ∀ l, ∀ b ∈ (Q l).support, Finsupp.weight r b ≤ P → (Q l).coeff b ∈ I)

/-- The initial row is unchanged. Each reduction row is multiplied by -t. -/
def shiftBox : System a v r w P D I where
  T i := exps (Q (some i))
  F i b := -Polynomial.X * Polynomial.C (atExp (Q (some i)) b)
  U := exps (Q none)
  A b := Polynomial.C (atExp (Q none) b)
  lower := by
    intro i b hb
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hb
    rw [W_map]
    exact hlt i d hd
  grade := by
    intro i b hb
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hb
    rw [W_map, atExp_map]
    exact grade_negX_C (hgrade (some i) d hd)
  initial := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hb
    rw [W_map, atExp_map]
    exact grade_C (hgrade none d hd)
  low := by
    intro i b hb
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hb
    rw [W_map, atExp_map]
    exact fun h => mem_negX_C (hlow (some i) d hd h)
  base := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hb
    rw [W_map, atExp_map]
    exact fun h => mem_C (hlow none d hd h)

private lemma row_eval {K : Type} [Field K] (ψ : MvPolynomial σ k →+* K) (x : Fin m → K)
    (q : MvPolynomial (Fin m) (MvPolynomial σ k)) :
    (∑ b ∈ exps q, ψ (atExp q b) * ∏ i, x i ^ b i) = eval₂Hom ψ x q := by
  rw [exps, Finset.sum_map, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [atExp_map]
  rfl

variable {τ J L F : Type} [Fintype J] [Field L] [Field F] [Algebra L F]
    {φ : MvPolynomial σ k →+* MvPolynomial τ F}
    {M : Option (Fin m) × J → F} {U : J → MvPolynomial (Fin m) L} {ρ : Fin m → τ}

/-- It suffices to evaluate the shifted input rows before adjoining t. -/
theorem shiftBox_wittRows (p : ℕ) [Fact p.Prime]
    (he : ∀ {K : Type} [Field K] (g : F →+* K) (z : τ → K) (x : Fin m → K)
        (l : Option (Fin m)),
      let y := fun j : Fin m =>
        (positiveWitt p (z ∘ ρ) + positiveWitt p x).coeff (j.val+1)
      eval₂Hom ((eval₂Hom g z).comp φ) x (Q l) =
        ∑ j, g (M (l,j)) * eval₂Hom (g.comp (algebraMap L F)) y (U j)) :
    (shiftBox Q hlt hgrade hlow).WittRows p φ M U ρ := by
  intro K inst g t z x
  let e := (Polynomial.eval₂RingHom (eval₂Hom g z) t).comp (Polynomial.mapRingHom φ)
  have hC (f : MvPolynomial σ k) :
      e (Polynomial.C f) = (eval₂Hom g z).comp φ f := by simp [e]
  have hX : e Polynomial.X = t := by simp [e]
  dsimp only [shiftBox]
  constructor
  · rw [← he g z x none, ← row_eval]
    exact Finset.sum_congr rfl fun b _ => congrArg (· * ∏ i, x i ^ b i) (hC _)
  · intro i
    rw [← he g z x (some i), ← row_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_neg, hX, hC, mul_assoc]

#print axioms shiftBox_wittRows
end
end Buchi.S9.Reduction.System
