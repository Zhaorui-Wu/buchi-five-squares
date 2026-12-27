import FrameSeed

open IntermediateField AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4.Window.NF.RR

namespace Buchi.S4
noncomputable section

variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {q : valuationSubringInProof k D} {X Y : D}

/-- A nonzero combination has a unique term of maximal pole order. -/
private theorem independent_of_orders {ι : Type} [Fintype ι]
    {v : ι → D} (d : ι → ℤ) (hd : Function.Injective d)
    (hv : ∀ i, q.1 (v i) = WithZero.exp (d i)) : LinearIndependent k v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  by_contra hi
  let S := Finset.univ.filter (fun j => c j ≠ 0)
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image d ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  have he (l) (hl : c l ≠ 0) : q.1 (c l • v l) = WithZero.exp (d l) := by
    rw [Algebra.smul_def,map_mul,q.2.2 (c l) hl,one_mul,hv]
  have hj' := he j (Finset.mem_filter.mp hj).2
  have hsum : q.1 (∑ l, c l • v l) = q.1 (c j • v j) := by
    apply q.1.map_sum_eq_of_lt (Finset.mem_univ j)
    intro l hl
    rw [hj']
    by_cases hn : c l = 0
    · rw [hn,zero_smul,map_zero]
      exact pos_of_ne_zero WithZero.exp_ne_zero
    rw [he l hn,WithZero.exp_lt_exp]
    exact lt_of_le_of_ne (hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ l,hn⟩))
      (fun h => (Finset.mem_sdiff.mp hl).2 (Finset.mem_singleton.mpr (hd h)))
  rw [h,map_zero,hj'] at hsum
  exact WithZero.exp_ne_zero hsum.symm

/-- The six columns are in decreasing order of pole degree, with
the simple pole missing in genus one. -/
def seedMonomials (X Y : D) : Fin 6 → D := ![X^3,X*Y,X^2,Y,X,1]

theorem seed_independent (hX : PurePole q 2 X) (hY : PurePole q 3 Y) :
    LinearIndependent k (seedMonomials X Y) := by
  apply independent_of_orders (q := q) ![6,5,4,3,2,0]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  intro i
  fin_cases i
  · change q.1 (X^3) = WithZero.exp 6
    rw [pow_succ,pow_two]
    exact ((hX.mul hX).mul hX).eq
  · exact (hX.mul hY).eq
  · change q.1 (X^2) = WithZero.exp 4
    rw [pow_two]
    exact (hX.mul hX).eq
  · exact hY.eq
  · exact hX.eq
  · simp [seedMonomials]

theorem seed_relation [IsAlgClosed k] [submoduleInProof_4 k D]
    (hg : genusImpl k D = 1) (hX : PurePole q 2 X) (hY : PurePole q 3 Y) :
    ∃ c : Fin 6 → k, c 0 ≠ 0 ∧ Y^2 = ∑ i, c i • seedMonomials X Y i := by
  obtain ⟨a,b,c,d,e,f,ha,h⟩ := poleCubic hg hX hY
  refine ⟨![a,b,c,d,e,f],ha,?_⟩
  rw [h]
  simp [Fin.sum_univ_succ,seedMonomials,Algebra.smul_def,mul_assoc,add_assoc]

theorem seed_unique (hX : PurePole q 2 X) (hY : PurePole q 3 Y) {c d : Fin 6 → k}
    (hc : Y^2 = ∑ i, c i • seedMonomials X Y i)
    (hd : Y^2 = ∑ i, d i • seedMonomials X Y i) : c = d :=
  funext (Fintype.linearIndependent_iffₛ.mp (seed_independent hX hY) c d (hc.symm.trans hd))

local notation "AA" => AlgebraicNumbers

/-- A section is a rational expression over its numerator field.
The trace denominator is not evaluated at the physical point. -/
theorem sectionValue_mem [Algebra AA D] {E : IntermediateField ℚ AA} {n : ℕ}
    (A : ℤ) (Q : Fin n → Polynomial ℤ) (v u : D) (N : Fin n → Polynomial E) :
    letI : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
    sectionValue A Q v u N ∈ E⟮u,v⟯ := by
  let _ : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
  have hu : u ∈ E⟮u,v⟯ := subset_adjoin E _ (by simp)
  have hv : v ∈ E⟮u,v⟯ := subset_adjoin E _ (by simp)
  have hp (p : Polynomial E) : Polynomial.aeval v (p.map E.val.toRingHom) ∈ E⟮u,v⟯ := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add,map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [Polynomial.map_monomial,← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
        Polynomial.aeval_C,Polynomial.aeval_X]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hv n)
  unfold sectionValue
  refine div_mem ?_ (hp _)
  apply (E⟮u,v⟯).sum_mem
  intro i _
  exact mul_mem (hp _) (pow_mem (mul_mem ((E⟮u,v⟯).intCast_mem A) hu) i.val)

#print axioms seed_relation
#print axioms seed_unique
#print axioms sectionValue_mem
end
end Buchi.S4
