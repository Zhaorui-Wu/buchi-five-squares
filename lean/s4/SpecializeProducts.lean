import SpecializeDenominator
open MordellPlaneCurves.Arithmetic.PlaneModel Polynomial
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {I : Type} {d e k : ℕ} {Y Z : ℝ} {x : AA}

theorem House.zeroLike (h : House x d Y) : House 0 d Y :=
  ⟨h.pos,h.den,by simpa using (isIntegral_zero : IsIntegral ℤ (0:AA)),
    fun σ => by simp [le_of_lt (Real.exp_pos Y)]⟩

theorem House.neg (h : House x d Y) : House (-x) d Y :=
  ⟨h.pos,h.den,by rw [mul_neg]; exact h.integral.neg,fun σ => by simpa using h.arch σ⟩

theorem House.sum {s : Finset I} (hs : s.Nonempty) (f : I → AA)
    (hf : ∀ i ∈ s, House (f i) d Y)
    (hz : 0 ≤ Z) (hc : (s.card:ℝ) ≤ Real.exp Z) :
    House (∑ i ∈ s, f i) d (Y+Z) := by
  obtain ⟨i,hi⟩ := hs
  have h := (hf i hi).mono (le_add_of_nonneg_right hz)
  refine ⟨h.pos,h.den,?_,?_⟩
  · rw [Finset.mul_sum]
    exact IsIntegral.sum _ (fun j hj => (hf j hj).integral)
  intro σ
  rw [map_sum,Real.exp_add]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun j hj => (hf j hj).arch σ)).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

def PolyHouse (p : Polynomial AA) (d : ℕ) (Y : ℝ) := ∀ i, House (p.coeff i) d Y

variable {p q : Polynomial AA}

theorem PolyHouse.neg (hp : PolyHouse p d Y) : PolyHouse (-p) d Y := by
  intro i
  rw [coeff_neg]
  exact (hp i).neg

theorem PolyHouse.sum {s : Finset I} (hs : s.Nonempty) (f : I → Polynomial AA)
    (hf : ∀ i ∈ s, PolyHouse (f i) d Y)
    (hz : 0 ≤ Z) (hc : (s.card:ℝ) ≤ Real.exp Z) :
    PolyHouse (∑ i ∈ s, f i) d (Y+Z) := by
  intro j
  rw [finsetSum_coeff]
  exact House.sum hs _ (fun i hi => hf i hi j) hz hc

/-- Expand only the *first* factor. The cost of convolution is at most
k+1 even if the second polynomial is a product of many factors. -/
theorem PolyHouse.mul (hp : PolyHouse p d Y) (hq : PolyHouse q e Z)
    (hk : p.natDegree ≤ k) :
    PolyHouse (p*q) (d*e) (Y+Z+(k+1)) := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hk),Finset.sum_mul]
  apply PolyHouse.sum (show (Finset.range (k+1)).Nonempty from
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩) _
  · intro i _ j
    rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    split
    · exact (hp i).mul (hq _)
    · rw [mul_zero]
      exact ((hp i).mul (hq 0)).zeroLike
  · positivity
  · rw [Finset.card_range,Nat.cast_succ]
    linarith [Real.add_one_le_exp ((k:ℝ)+1)]

theorem PolyHouse.prod (s : Finset I) (f : I → Polynomial AA)
    (hf : ∀ i, PolyHouse (f i) d Y) (hk : ∀ i, (f i).natDegree ≤ k) :
    PolyHouse (∏ i ∈ s, f i) (d^s.card) (s.card * (Y+(k+1))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero,Nat.cast_zero,zero_mul]
    have h : House 1 1 0 :=
      ⟨Nat.one_pos,by simp,by simp [isIntegral_one],fun _ => by simp⟩
    intro i
    rw [coeff_one]
    split
    · exact h
    · exact h.zeroLike
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ',Nat.cast_add,Nat.cast_one]
    convert (hf i).mul ih (hk i) using 1
    ring

#print axioms PolyHouse.prod
end Buchi.S4.Window.NF
