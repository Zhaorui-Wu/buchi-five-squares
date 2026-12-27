import SamplingCertificate
open Matrix
noncomputable section
namespace Buchi.S4

variable {k κ : Type} [Field k] [Fintype κ] [DecidableEq κ]

/-- One common local bound for the normalization determinant and every
numerator determinant. At nonarchimedean places no factorial occurs. -/
theorem minorBounds (v : AbsoluteValue k ℝ) (D : Matrix κ κ k) (b : κ → k)
    (H : κ → ℝ) (hD : ∀ i j, v (D i j) ≤ H i) (hb : ∀ i, v (b i) ≤ H i)
    (M : Matrix κ κ k) (hm : M = D ∨ ∃ j, M = D.updateCol j b) :
    v M.det ≤ (Nat.factorial (Fintype.card κ) : ℝ) * ∏ i, H i ∧
      (IsNonarchimedean v → v M.det ≤ ∏ i, H i) := by
  have h (i j : κ) : v (M i j) ≤ H i := by
    rcases hm with rfl|⟨a,rfl⟩
    · exact hD i j
    by_cases ha : j = a
    · subst j; simpa using hb i
    · simpa [ha] using hD i j
  have ht (σ : Equiv.Perm κ) :
      v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∏ i, H i := by
    have hs (a : k) : v (Equiv.Perm.sign σ • a) = v a := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s|s <;> simp [s, Units.smul_def]
    rw [hs, map_prod]
    exact (Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (Equiv.prod_comp σ H)
  rw [Matrix.det_apply]
  constructor
  · refine (v.sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => ht σ).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  · intro hv
    exact hv.apply_sum_univ_le.trans (ciSup_le ht)

/-- Apply the common local bound directly to the selected sample
matrix. Each selected row costs the nth power of its coordinate bound. -/
theorem sampleMinorBounds {n : ℕ} (v : AbsoluteValue k ℝ)
    (w : Fin (n^2+1) → k) (j : SampleIndex n)
    (r : SampleIndex n ↪ Option (Fin (n^2+1)))
    (H : Fin (n^2+1) → ℝ) (hH : ∀ i, 1 ≤ H i)
    (hx : ∀ i, v (i.val:k) ≤ H i) (hw : ∀ i, v (w i) ≤ H i)
    (M : Matrix (SampleIndex n) (SampleIndex n) k)
    (hm : let D := (augmented (sampleMatrix w) j).submatrix r id
          M = D ∨ ∃ l, M = D.updateCol l (rhs r)) :
    let B := ∏ i, (r i).elim 1 (fun l => H l ^ n)
    v M.det ≤ (Nat.factorial (Fintype.card (SampleIndex n)) : ℝ) * B ∧
      (IsNonarchimedean v → v M.det ≤ B) := by
  apply minorBounds v ((augmented (sampleMatrix w) j).submatrix r id) (rhs r)
    (fun i => (r i).elim 1 (fun l => H l ^ n)) _ _ M hm
  · intro i m
    change v (augmented (sampleMatrix w) j (r i) m) ≤ _
    cases r i with
    | none =>
      change v ((Pi.single j (1:k) : SampleIndex n → k) m) ≤ 1
      by_cases h : m = j <;> simp [h]
    | some l =>
      change v (m.val.prod fun a e => (![(l.val:k),w l] : Fin 2 → k) a ^ e) ≤ H l ^ n
      have h (a : Fin 2) : v ((![ (l.val:k), w l] : Fin 2 → k) a) ≤ H l := by
        fin_cases a
        · exact hx l
        · exact hw l
      rw [Finsupp.prod, map_prod]
      simp only [map_pow]
      refine (Finset.prod_le_prod₀ (fun a _ => pow_nonneg (v.nonneg _) _)
        (fun a _ => pow_le_pow_left₀ (v.nonneg _) (h a) (m.val a))).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (hH l) m.property
  · intro i
    unfold rhs
    cases r i with
    | none => simp
    | some l =>
      change v 0 ≤ H l ^ n
      rw [map_zero]
      exact pow_nonneg (zero_le_one.trans (hH l)) n

#print axioms sampleMinorBounds
end Buchi.S4
