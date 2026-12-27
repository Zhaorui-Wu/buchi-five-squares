import SamplingGrid
open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
noncomputable section
namespace Buchi.S4

/-- The actual columns: all exponent pairs of total degree at most n. -/
def SampleIndex (n : ℕ) := {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ n}

def indexEmbedding (n : ℕ) : SampleIndex n ↪ (Fin 2 → Fin (n+1)) := by
  classical
  let f : SampleIndex n → Fin 2 → Fin (n+1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le (by
      by_cases h : m.val i = 0
      · simp [h]
      exact (Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h)).trans m.property)⟩
  have h : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun he i)
  exact ⟨f,h⟩

instance (n : ℕ) : Fintype (SampleIndex n) :=
  Fintype.ofInjective (indexEmbedding n) (indexEmbedding n).injective

instance (n : ℕ) : DecidableEq (SampleIndex n) := Classical.typeDecidableEq _

theorem sampleColumns (n : ℕ) : Fintype.card (SampleIndex n) ≤ (n+1)^2 := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective (indexEmbedding n)
    (indexEmbedding n).injective

variable {k : Type} [Field k] {n : ℕ}

def samplePolynomial (c : SampleIndex n → k) : MvPolynomial (Fin 2) k :=
  ∑ m, monomial m.val (c m)

def sampleCoeffs (G : MvPolynomial (Fin 2) k) (n : ℕ) : SampleIndex n → k :=
  fun m => G.coeff m.val

theorem sampleCoeff (c : SampleIndex n → k) (m : SampleIndex n) :
    (samplePolynomial c).coeff m.val = c m := by
  classical
  rw [samplePolynomial, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    exact (coeff_monomial _ _ _).trans (ite_eq_right_iff.mpr (fun h => (hb (Subtype.ext h)).elim))
  · simp

theorem sampleDegree (c : SampleIndex n → k) : (samplePolynomial c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le m.val _).trans m.property

theorem sampleInvert {G : MvPolynomial (Fin 2) k} (hd : G.totalDegree ≤ n) :
    samplePolynomial (sampleCoeffs G n) = G := by
  ext m
  by_cases h : (m.sum fun _ e => e) ≤ n
  · exact sampleCoeff (sampleCoeffs G n) ⟨m,h⟩
  · have hh : n < ∑ i ∈ m.support, m i := not_le.mp h
    rw [coeff_eq_zero_of_totalDegree_lt ((sampleDegree _).trans_lt hh),
      coeff_eq_zero_of_totalDegree_lt (hd.trans_lt hh)]

def sampleMatrix (w : Fin (n^2+1) → k) : Matrix (Fin (n^2+1)) (SampleIndex n) k :=
  Matrix.of fun i m => m.val.prod fun j e => (![(i.val:k),w i] : Fin 2 → k) j ^ e

theorem sampleMulVec (w : Fin (n^2+1) → k) (c : SampleIndex n → k) (i : Fin (n^2+1)) :
    ((sampleMatrix w).mulVec c) i = eval ![(i.val:k), w i] (samplePolynomial c) := by
  rw [Matrix.mulVec, dotProduct, samplePolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial, mul_comm]
  rfl

variable [IsAlgClosed k] {F : Type} [Field F] [Algebra k F] [submoduleInProof_4 k F]

/-- The kernel of the explicit monomial evaluation matrix is the
one-dimensional coefficient line, not merely a subspace of it. -/
theorem sampleMatrixLine {x y : F} (hx : Transcendental k x)
    (hy : y ∈ pImpl (natDegreeBound k x)⁻) (hn : finrank k⟮x⟯ F = n)
    {G : MvPolynomial (Fin 2) k} (hi : Irreducible G) (hr : aeval ![x,y] G = 0)
    (hd : G.totalDegree = n)
    {P : Fin (n ^ 2 + 1) → valuationSubringInProof k F} (hinj : Function.Injective P)
    (hP : ∀ i, (natDegreeBound k x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val : k))
    (c : SampleIndex n → k) :
    (sampleMatrix (fun i => (P i).ev y)).mulVec c = 0 ↔
      ∃ a : k, c = a • sampleCoeffs G n := by
  rw [funext_iff]
  simp only [sampleMulVec, Pi.zero_apply]
  rw [sampleLine hx hy hn hi hr hd hinj hP (sampleDegree c)]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    funext m
    rw [← sampleCoeff c m, ha, coeff_smul]
    rfl
  · rintro ⟨a,rfl⟩
    refine ⟨a,?_⟩
    have he := sampleInvert (show (a • G).totalDegree ≤ n from (totalDegree_smul_le _ _).trans hd.le)
    have hc : sampleCoeffs (a • G) n = a • sampleCoeffs G n := by
      funext i
      exact coeff_smul _ _ _
    rwa [hc] at he

#print axioms sampleMatrixLine
end Buchi.S4
