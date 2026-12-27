import JetBiMul

/-! The Sylvester determinant enjoys separate budgets per column. No fixed
multiple per finite place is allowed, even for factorials or convolutions. -/
open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
variable {K I : Type} [Field K] [NumberField K] {d e : ℕ}

structure Entry (p : Place K) (d e : ℕ) (f : K[X][X]) (A : ℝ) : Prop where
  outer : f.natDegree ≤ d
  inner : ∀ i, (f.coeff i).natDegree ≤ e
  size : ∀ i j, v p ((f.coeff i).coeff j) ≤ A

theorem Entry.zero (p : Place K) (d e : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    Entry p d e 0 A := by
  constructor <;> simp [ha]

theorem prodLocal (p : Place K) (f : I → K[X][X]) (a : I → ℝ)
    (h : ∀ i, Entry p d e (f i) (a i)) (S : Finset I) (i j : ℕ) :
    v p (((∏ t ∈ S, f t).coeff i).coeff j) ≤
      (conv p d * conv p e)^S.card * ∏ t ∈ S, a t := by
  classical
  induction S using Finset.induction_on generalizing i j with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero,mul_one,coeff_one]
    split <;> simp [coeff_one] <;> split <;> simp
  | @insert t S ht ih =>
    rw [Finset.prod_insert ht,Finset.prod_insert ht,Finset.card_insert_of_notMem ht]
    exact (biMul p (f t) _ (h t).outer (h t).inner (h t).size ih i j).trans_eq (by ring)

variable [Fintype I] [DecidableEq I]

theorem detLocal (p : Place K) (M : Matrix I I K[X][X]) (a : I → ℝ)
    (h : ∀ t k, Entry p d e (M t k) (a k)) (i j : ℕ) :
    v p ((M.det.coeff i).coeff j) ≤
      (conv p (Fintype.card I) * (conv p d * conv p e)) ^ Fintype.card I * ∏ t, a t := by
  let r := Fintype.card I
  let u := (conv p d * conv p e)^r * ∏ t, a t
  let Z := fun σ : Equiv.Perm I => Equiv.Perm.sign σ • ∏ t, M (σ t) t
  have ht (σ : Equiv.Perm I) : v p (((Z σ).coeff i).coeff j) ≤ u := by
    have h' := prodLocal p (fun t => M (σ t) t) a (fun t => h _ _) Finset.univ i j
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
      simpa only [Z,hs,one_smul,Units.neg_smul,coeff_neg,map_neg_eq_map,u,r,
        Finset.card_univ] using h'
  have hu : 0 ≤ u := ((v p).nonneg _).trans (ht 1)
  rw [Matrix.det_apply,finsetSum_coeff,finsetSum_coeff,mul_pow,mul_assoc]
  change v p (∑ σ, ((Z σ).coeff i).coeff j) ≤ conv p r ^ r * u
  by_cases he : arch p = true
  · apply ((v p).sum_le _ _).trans ((Finset.sum_le_sum (fun σ _ => ht σ)).trans _)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul,conv,if_pos he]
    apply mul_le_mul_of_nonneg_right _ hu
    exact (show (r.factorial:ℝ) ≤ (r:ℝ)^r by exact_mod_cast Nat.factorial_le_pow r).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  rw [conv,if_neg he,one_pow,one_mul]
  exact (ultra p (Bool.eq_false_iff.mpr he)).apply_sum_univ_le.trans (ciSup_le ht)

#print axioms detLocal
end Buchi.S4.Window.NF.RR.JD
