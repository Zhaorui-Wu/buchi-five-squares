import JetEquationDef
import JetDiffDegree
import JetBiBound
import JetConstant
import TraceFromRRInput

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] {E : IntermediateField ℚ AA} [Algebra E K] {n : ℕ}

theorem equation_coeff_lt (p : Fin n → Polynomial E) (b : Row K) (i : Fin n) :
    (equation p b).coeff i.val = expand K b.e (localPlane p b.origin i) := by
  rw [equation,coeff_add,coeff_X_pow,finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [coeff_C_mul,coeff_X_pow,i.isLt.ne]
  · intro j _ hji
    have hj : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [coeff_C_mul,coeff_X_pow,hj.symm]
  · simp

theorem equation_box (p : Fin n → Polynomial E) (b : Row K) (hB : n ≤ B)
    (hd : ∀ i, (p i).natDegree ≤ n-i.val) (he : b.e ≤ B) : Box (equation p b) n (B^2) := by
  refine ⟨(equation_degree p b).le,fun i => ?_⟩
  rcases lt_trichotomy i n with hi|rfl|hi
  · rw [equation_coeff_lt p b ⟨i,hi⟩,natDegree_expand,sq]
    refine Nat.mul_le_mul (le_trans ?_ ((localDegree_le p b.origin hd).trans hB)) he
    exact Finset.le_sup (f := fun j => (localPlane p b.origin j).natDegree) (Finset.mem_univ _)
  · have ht := (equation_monic p b).coeff_natDegree
    rw [equation_degree] at ht
    simp [ht]
  · rw [coeff_eq_zero_of_natDegree_lt ((equation_degree p b).trans_lt hi)]; simp

theorem equation_BiBound [NumberField K] (p : Fin n → Polynomial E) (b : Row K)
    (hB : n ≤ B) (hd : ∀ i, (p i).natDegree ≤ n-i.val) (he : 0 < b.e) :
    BiBound (equation p b) (localPlaneHeight p b.origin) := by
  let g := fun i : Fin n × Fin (B+1) => (localPlane p b.origin i.1).coeff i.2.val
  have hU := effectiveTuple g
  refine ⟨_,hU,fun a i j => ?_⟩
  have ho := hU.one a
  have hz := zero_le_one.trans ho
  rcases lt_trichotomy i n with hi|hi|hi
  · let m : Fin n := ⟨i,hi⟩
    rw [equation_coeff_lt p b m,coeff_expand he]
    split
    · by_cases hj : j / b.e ≤ B
      · exact le_localMax (affine g) (v a) (some (m,⟨_,Nat.lt_succ_of_le hj⟩))
      have hb : (localPlane p b.origin m).natDegree ≤ localDegree p b.origin :=
        Finset.le_sup (f := fun m => (localPlane p b.origin m).natDegree) (Finset.mem_univ _)
      rw [coeff_eq_zero_of_natDegree_lt ((hb.trans
        ((localDegree_le p b.origin hd).trans hB)).trans_lt (lt_of_not_ge hj)),map_zero]
      exact hz
    rw [map_zero]; exact hz
  · have ht := (equation_monic p b).coeff_natDegree
    rw [equation_degree] at ht
    rw [hi,ht,coeff_one]
    split
    · rw [map_one]; exact ho
    rw [map_zero]; exact hz
  rw [coeff_eq_zero_of_natDegree_lt ((equation_degree p b).trans_lt hi),coeff_zero,map_zero]
  exact hz

#print axioms equation_BiBound
end Buchi.S4.Window.NF.RR.JD
