import JetRes
import JetBiDet

/-! Height of the implicit-derivative eliminant.  The large coefficients of
U,V occur in only n columns, whereas the original equation occurs in m.
Taking a common maximum over all columns here would lose the budget. -/
open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
  {F U V : K[X][X]}

private theorem constEntry (p : Place K) (f : K[X]) {a : ℝ}
    (hd : f.natDegree ≤ d) (ha : ∀ j, v p (f.coeff j) ≤ a) :
    Entry p 1 d (Polynomial.C f) a := by
  have h := ((v p).nonneg _).trans (ha 0)
  constructor
  · simp
  · rintro (_|i) <;> simp [hd]
  · rintro (_|i) j
    · simpa using ha j
    · simp [h]

private theorem linearEntry (p : Place K) (f g : K[X]) {a b : ℝ}
    (hd : f.natDegree ≤ d) (he : g.natDegree ≤ d)
    (ha : ∀ j, v p (f.coeff j) ≤ a) (hb : ∀ j, v p (g.coeff j) ≤ b)
    (ha' : 1 ≤ a) (hb' : 1 ≤ b) :
    Entry p 1 d (X * Polynomial.C g - Polynomial.C f) (a*b) := by
  have h := zero_le_one.trans ha'
  have h' := zero_le_one.trans hb'
  constructor
  · exact (natDegree_sub_le ..).trans
      (max_le ((natDegree_mul_C_le ..).trans natDegree_X_le) (by simp))
  · rintro (_|_|i)
    · simpa using hd
    · simpa using he
    · simp
  · rintro (_|_|i) j
    · simpa using (ha j).trans (le_mul_of_one_le_right h hb')
    · simpa using (hb j).trans (le_mul_of_one_le_left h' ha')
    · simp [mul_nonneg h h']

theorem jetRes_local (p : Place K) (n m : ℕ)
    (df : ∀ i, (F.coeff i).natDegree ≤ d)
    (du : ∀ i, (U.coeff i).natDegree ≤ d)
    (dv : ∀ i, (V.coeff i).natDegree ≤ d)
    {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : ∀ i j, v p ((F.coeff i).coeff j) ≤ a)
    (hu : ∀ i j, v p ((U.coeff i).coeff j) ≤ b)
    (hv : ∀ i j, v p ((V.coeff i).coeff j) ≤ c) (i j : ℕ) :
    v p (((jetRes F U V n m).coeff i).coeff j) ≤
      (conv p (n+m) * (conv p 1 * conv p d))^(n+m) * ((b*c)^n * a^m) := by
  let A := sylvester (F.map Polynomial.C)
    (Polynomial.C X * V.map Polynomial.C - U.map Polynomial.C) n m
  let H : Fin (n+m) → ℝ := Fin.addCases (fun _ => b*c) (fun _ => a)
  have h (r s) : Entry p 1 d (A r s) (H s) := by
    unfold A sylvester H
    refine Fin.addCases (fun s' => ?_) (fun s' => ?_) s
    · rw [Matrix.of_apply,Fin.addCases_left,Fin.addCases_left]
      split
      · rw [coeff_sub,coeff_C_mul,coeff_map,coeff_map]
        exact linearEntry p _ _ (du _) (dv _) (hu _) (hv _) hb hc
      · exact Entry.zero p _ _ (mul_nonneg (zero_le_one.trans hb) (zero_le_one.trans hc))
    · rw [Matrix.of_apply,Fin.addCases_right,Fin.addCases_right]
      split
      · rw [coeff_map]
        exact constEntry p _ (df _) (hf _)
      · exact Entry.zero p _ _ (zero_le_one.trans ha)
  have h' := detLocal p A H h i j
  rw [Fin.prod_univ_add,Fintype.card_fin] at h'
  simp only [H,Fin.addCases_left,Fin.addCases_right,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at h'
  exact h'

#print axioms jetRes_local
end Buchi.S4.Window.NF.RR.JD
