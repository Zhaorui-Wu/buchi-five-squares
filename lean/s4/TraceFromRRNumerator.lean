import TraceFromRRDescent
import SpecializeTraceNumerator

open Module Polynomial MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {n : ℕ} {l : ℝ}

/-- The order of the two indices is power of y, then power of ξ. -/
abbrev Col (n : ℕ) := Fin n × Fin (4*B^2+8+1)

def pack {R : Type} [CommRing R] {m : ℕ}
    (x : Fin n × Fin m → R) (i : Fin n) : Polynomial R :=
  ∑ j : Fin m, Polynomial.C (x (i,j)) * X^j.val

theorem pack_coeff {R : Type} [CommRing R] {m : ℕ}
    (x : Fin n × Fin m → R) (i : Fin n)
    (j : Fin m) : (pack x i).coeff j.val = x (i,j) := by
  simp only [pack,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem cost (hn : n ≤ B) (hl : 1 ≤ l) :
    2 * ((Fintype.card (Col n) : ℝ)^2 * (1 + (B:ℝ)^14 * l)) ≤ (B:ℝ)^25*l := by
  let m := Fintype.card (Col n)
  have hm : m ≤ 6*B^3 := by
    rw [show m = n*(4*B^2+8+1) by simp only [m,Fintype.card_prod,Fintype.card_fin]]
    exact (Nat.mul_le_mul_right _ hn).trans (by decide +kernel)
  have hh : 2 * ((m:ℝ)^2 * (1 + (B:ℝ)^14)) ≤ (B:ℝ)^25 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (1+B^14)
      (Nat.pow_le_pow_left hm 2))).trans (by decide +kernel : 2*((6*B^3)^2*(1+B^14)) ≤ B^25)
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (zero_le_one.trans hl))
  rw [mul_assoc 2,mul_assoc ((m:ℝ)^2),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hl le_rfl) (sq_nonneg _)) (by norm_num)

variable {E : IntermediateField ℚ AA} [NumberField E]
  {K I : Type} [Field K] [NumberField K] [Algebra E K] [IsGalois E K] [Fintype I]

private theorem pack_bounds {m : ℕ} {H : ℝ} (x : Fin n × Fin (m+1) → E)
    (hx : ∀ j, absoluteLogHeight (x j) ≤ H) :
    (∀ i, (pack x i).natDegree ≤ m) ∧
      ∀ i t, t ≤ m → absoluteLogHeight ((pack x i).coeff t) ≤ H := by
  constructor
  · intro i
    unfold pack
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ j.isLt)
  intro i t ht
  let j : Fin (m+1) := ⟨t,Nat.lt_succ_of_le ht⟩
  change absoluteLogHeight ((pack x i).coeff j.val) ≤ _
  rw [pack_coeff]
  exact hx _

theorem packData {m : ℕ} (x : Fin n × Fin (m+1) → E) (hm : m = 4*B^2+8)
    (hx : ∀ j, absoluteLogHeight (x j) ≤ (B:ℝ)^25*l) : NumeratorData (pack x) l := by
  have hp := pack_bounds (m := m) x hx
  exact ⟨fun i => (hp.1 i).trans hm.le,fun i t ht => hp.2 i t (ht.trans hm.ge)⟩

/-- All basis vectors at once, with their equations over K and the
coefficient height bound over E required by the trace construction. -/
theorem numeratorBasis {m : ℕ} (A : Matrix I (Fin n × Fin (m+1)) K)
    (hm : m = 4*B^2+8) (hn : n ≤ B) (hl : 1 ≤ l)
    (hA : ∀ i j, absoluteLogHeight (A i j) ≤ (B:ℝ)^14*l) (hs : Stable E A) :
    ∃ (b : Basis (Fin (finrank K (solutions A))) K (solutions A))
        (N : Fin (finrank K (solutions A)) → Fin n → Polynomial E),
      (∀ t i j, algebraMap E K ((N t i).coeff (j : Fin (m+1)).val) = (b t).val (i,j)) ∧
      ∀ t, NumeratorData (N t) l := by
  obtain ⟨b,u,hu,hb⟩ := descendBasis A (by positivity) hA hs
  have hc : 2 * ((Fintype.card (Fin n × Fin (m+1)) : ℝ)^2 * (1 + (B:ℝ)^14 * l)) ≤
      (B:ℝ)^25*l := by rw [hm]; exact cost hn hl
  refine ⟨b,fun t => pack (u t),?_,
    fun t => packData (u t) hm (fun j => (hb t j).trans hc)⟩
  intro t i j
  exact (congrArg (algebraMap E K) (pack_coeff (u t) i j)).trans (hu t (i,j))

#print axioms numeratorBasis
end Buchi.S4.Window.NF.RR
