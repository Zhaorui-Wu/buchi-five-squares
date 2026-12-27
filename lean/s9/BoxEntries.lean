import BoxBase
import WeightedDet

/-! Tracking weights and the low-row ideal through every reduction of the box.
    The grading v used to divide may differ from the raw charge r. -/
open MvPolynomial
namespace Buchi.S9
namespace Reduction
noncomputable section
variable {ι σ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {a v r : ι → ℕ} {w : σ → ℕ}

abbrev Entry (σ K : Type*) [Field K] := Polynomial (MvPolynomial σ K)
def coords (x : Box a) : ι → ℕ := fun i => (x i).val

omit [DecidableEq ι] in
theorem wadd (v e b : ι → ℕ) : W v (e+b) = W v e + W v b := by
  simp [W, Nat.mul_add, Finset.sum_add_distrib]

theorem wsingle (v : ι → ℕ) (i : ι) (k : ℕ) :
    W v (Pi.single i k) = v i * k := by
  unfold W
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

omit [DecidableEq ι] in
theorem wmono {e b : ι → ℕ} (h : b ≤ e) : W v b ≤ W v e :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

private lemma split (a e : ι → ℕ) :
    (∃ x : Box a, e = coords x) ∨ ∃ (i : ι) (d : ι → ℕ), e = d + Pi.single i (a i) := by
  by_cases h : ∀ i, e i < a i
  · exact Or.inl ⟨fun i => ⟨e i,h i⟩,rfl⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have le : Pi.single i (a i) ≤ e := by
    intro j
    by_cases eq : j = i
    · subst j
      simpa using hi
    · simp [Pi.single_eq_of_ne eq]
  exact Or.inr ⟨i,_,(tsub_add_cancel_of_le le).symm⟩

def Grade (w : σ → ℕ) (x : Entry σ K) (l h : ℕ) :=
  ∀ k b, (x.coeff k).coeff b ≠ 0 → Finsupp.weight w b + l = h

theorem grade_sum {α : Type*} {s : Finset α} {f : α → Entry σ K} {l h : ℕ}
    (hs : ∀ i ∈ s, Grade w (f i) l h) : Grade w (∑ i ∈ s, f i) l h := by
  intro k b hk
  rw [Polynomial.finsetSum_coeff, coeff_sum] at hk
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact hs i hi _ _ hn

theorem grade_mul {x y : Entry σ K} {l m h : ℕ}
    (hx : Grade w x m h) (hy : Grade w y l m) : Grade w (x*y) l h := by
  intro k b hk
  classical
  rw [Polynomial.coeff_mul, coeff_sum] at hk
  obtain ⟨⟨i,j⟩,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  dsimp only at hn
  rw [coeff_mul] at hn
  obtain ⟨⟨d,e⟩,hd,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  dsimp only at he
  have hde : d + e = b := by simpa using hd
  rw [← hde, map_add, add_assoc,
    hy j e (right_ne_zero_of_mul he), hx i d (left_ne_zero_of_mul he)]

theorem grade_add {x : Entry σ K} {l h : ℕ} (hx : Grade w x l h) (d : ℕ) :
    Grade w x (d+l) (d+h) := by
  intro k b hk
  rw [add_left_comm, hx k b hk]

variable {T : ι → Finset (ι → ℕ)} {F : ι → (ι → ℕ) → Entry σ K}
    {N : (ι → ℕ) → Box a → Entry σ K}
    (hle : ∀ i, ∀ b ∈ T i, W v b < v i * a i)
    (hn : ∀ x y : Box a, N (coords x) y = if x=y then 1 else 0)
    (hr : ∀ i e y, N (e + Pi.single i (a i)) y = ∑ b ∈ T i, F i b * N (e+b) y)

include hle hn hr
theorem normal_grade (hf : ∀ i, ∀ b ∈ T i, Grade w (F i b) (W v b) (v i * a i))
    (e : ι → ℕ) (y : Box a) : Grade w (N e y) (W v (coords y)) (W v e) := by
  induction e using (measure (W v)).wf.induction with
  | h e ih =>
    rcases split a e with ⟨x,rfl⟩|⟨i,d,rfl⟩
    · rw [hn]
      split
      · next he =>
        subst x
        intro k b hk
        classical
        by_cases h : k = 0
        · subst k
          simp [coeff_one] at hk
          simp [← hk]
        · simp [Polynomial.coeff_one,h] at hk
      · intro k b hk
        simp at hk
    rw [hr,wadd,wsingle]
    apply grade_sum
    intro b hb
    apply grade_mul (grade_add (hf i b hb) (W v d))
    rw [← wadd]
    exact ih _ (show W v (d+b) < W v (d+Pi.single i (a i)) by
      rw [wadd,wadd,wsingle]
      exact Nat.add_lt_add_left (hle i b hb) _)

variable {I : Ideal (MvPolynomial σ K)} {P D : ℕ}

theorem normal_low (hf : ∀ i, ∀ b ∈ T i, W r b ≤ P → ∀ k, (F i b).coeff k ∈ I)
    (y : Box a) (hy : W r (coords y) ≤ P) (e : ι → ℕ) :
    e = coords y ∨ N e y ∈ I.map Polynomial.C := by
  induction e using (measure (W v)).wf.induction with
  | h e ih =>
    rcases split a e with ⟨x,rfl⟩|⟨i,d,rfl⟩
    · rw [hn]
      split
      · next h => exact .inl (congrArg coords h)
      · exact .inr (zero_mem _)
    right
    rw [hr]
    apply Ideal.sum_mem
    intro b hb
    rcases ih (d+b) (show W v (d+b) < W v (d+Pi.single i (a i)) by
      rw [wadd,wadd,wsingle]
      exact Nat.add_lt_add_left (hle i b hb) _) with he|hmem
    · have hle' : W r b ≤ P := (wmono (show b ≤ coords y by
        rw [← he]; exact le_add_left le_rfl)).trans hy
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_C_iff.mpr (hf i b hb hle'))
    · exact Ideal.mul_mem_left _ _ hmem

omit hle hn hr in
def mat (N : (ι → ℕ) → Box a → Entry σ K)
    (U : Finset (ι → ℕ)) (A : (ι → ℕ) → Entry σ K) : Matrix (Box a) (Box a) (Entry σ K) :=
  Matrix.of fun y x => ∑ b ∈ U, A b * N (coords x + b) y

theorem matrix_controls {U : Finset (ι → ℕ)} {A : (ι → ℕ) → Entry σ K}
    (hf : ∀ i, ∀ b ∈ T i, Grade w (F i b) (W v b) (v i * a i))
    (ha : ∀ b ∈ U, Grade w (A b) (W v b) D)
    (hF : ∀ i, ∀ b ∈ T i, W r b ≤ P → ∀ k, (F i b).coeff k ∈ I)
    (hA : ∀ b ∈ U, W r b ≤ P → ∀ k, (A b).coeff k ∈ I) :
    (∀ y ∈ lowRows r a P, ∀ x k, ((mat N U A) y x).coeff k ∈ I) ∧
    (∀ y x, Grade w ((mat N U A) y x) (W v (coords y)) (D + W v (coords x))) := by
  constructor
  · intro y hy x
    apply Ideal.mem_map_C_iff.mp
    have hy' : W r (coords y) ≤ P := (mem_lowRows y).mp hy
    simp only [mat,Matrix.of_apply]
    apply Ideal.sum_mem
    intro b hb
    rcases normal_low hle hn hr hF y hy' (coords x + b) with he | hm
    · have h : W r b ≤ P := (wmono (show b ≤ coords y by rw [← he]; exact le_add_left le_rfl)).trans hy'
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_C_iff.mpr (hA b hb h))
    · exact Ideal.mul_mem_left _ _ hm
  · intro y x
    simp only [mat,Matrix.of_apply]
    apply grade_sum
    intro b hb
    rw [add_comm D]
    apply grade_mul (grade_add (ha b hb) (W v (coords x)))
    rw [← wadd]
    exact normal_grade hle hn hr hf _ _

#print axioms matrix_controls

end
end Reduction
end Buchi.S9
