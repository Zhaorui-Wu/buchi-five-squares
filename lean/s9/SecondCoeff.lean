import SecondJetDegree
import SecondHomogeneous
import BoxToJets

/-! §9. One polynomial in the 21 vertical increments encodes all
homogeneous coefficients of a second-box row. -/
open Polynomial
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S9
noncomputable section

def incVert (b : Fin 21 →₀ ℕ) : Vert →₀ ℕ := b.mapDomain vertIndex

theorem incVert_weight (p : ℕ) (b : Fin 21 →₀ ℕ) :
    Finsupp.weight (slotWeight p) (incVert b) = Finsupp.weight (rawSide p) b := by
  rw [incVert, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj vertIndex.injective]
  rfl

variable {k : Type} [Field k]

/-- The increment weight is bounded even for nonzero constant coefficients,
where the truncated natural subtraction in a degree bound would not suffice. -/
theorem verticalPair_support (p : ℕ) [Fact p.Prime] (g : PairSlots k 21) (d : ℕ)
    (hg : (pairScale k 21 p g).natDegree ≤ d) :
    ∀ I ∈ (verticalPairShift k p g).support, Finsupp.weight (slotWeight p) I ≤ d := by
  let G := verticalPairShift k p g
  have hdeg : (slotScale (pairScale k 21 p) (slotWeight p) G).natDegree ≤ d := by
    rw [show G = _ from rfl, verticalPair_comm]
    exact natDegree_map_le.trans hg
  intro I hI
  by_contra! h
  have hz : pairScale k 21 p (G.coeff I) = 0 := by
    apply Polynomial.ext
    intro j
    have he := slotScale_coeff (pairScale k 21 p) (slotWeight p) G I
      (j + Finsupp.weight (slotWeight p) I)
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega)), coeff_X_pow_mul] at he
    simpa using he.symm
  have he : (pairScale k 21 p (G.coeff I)).eval 1 = G.coeff I :=
    raw_at_one _ 21 p (raw_at_one C 21 p (fun _ => eval_C)) _
  rw [hz, eval_zero] at he
  exact MvPolynomial.mem_support_iff.mp hI he.symm

/-- Homogenize at the complementary weight on exactly the finite support
of the original translation, recovering zero off that support as well. -/
theorem second_rows_exist (p : ℕ) [Fact p.Prime] (f : (Slots k 21)[X]) (d : ℕ)
    (hf : (secondScale k p f).natDegree ≤ d) :
    ∃ Q : MvPolynomial (Fin 21) (SecondSlots k),
      (∀ b ∈ Q.support, ∀ i ∈ (Q.coeff b).support,
        Finsupp.weight (secondWeight p) i + Finsupp.weight (rawSide p) b = d) ∧
      (∀ b, flattenSecond k (Q.coeff b) = secondVertical p (incVert b) f) := by
  classical
  let g := secondEmbed k p f
  let G := verticalPairShift k p g
  have inj : Function.Injective incVert := Finsupp.mapDomain_injective vertIndex.injective
  let s := G.support.preimage incVert inj.injOn
  have hd (b : Fin 21 →₀ ℕ) :
      (secondScale k p (secondVertical p (incVert b) f)).natDegree ≤
        d - Finsupp.weight (rawSide p) b := by
    rw [← incVert_weight]
    exact secondVertical_degree k p f d hf _
  choose H hhom hflat using fun b => second_homogeneous p _ _ (hd b)
  let Q : MvPolynomial (Fin 21) (SecondSlots k) :=
    ∑ b ∈ s, MvPolynomial.monomial b (H b)
  have hcoeff (b) : Q.coeff b = if b ∈ s then H b else 0 := by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨Q, ?_, ?_⟩
  · intro b hb i hi
    have hbs : b ∈ s := by
      by_contra hn
      exact MvPolynomial.mem_support_iff.mp hb (by rw [hcoeff, ite_eq_right hn])
    have hw : Finsupp.weight (rawSide p) b ≤ d := by
      rw [← incVert_weight]
      exact verticalPair_support p g d hf _ (Finset.mem_preimage.mp hbs)
    rw [hcoeff, ite_eq_left hbs] at hi
    rw [hhom b (MvPolynomial.mem_support_iff.mp hi), Nat.sub_add_cancel hw]
  · intro b
    rw [hcoeff]
    split_ifs with hb
    · exact hflat b
    · have hι : Function.Injective (secondEmbed k p) :=
        (MvPolynomial.C_injective _ _).comp
          (expand_injective (pow_pos (Fact.out : p.Prime).pos _))
      apply hι
      rw [map_zero, map_zero, secondVertical_embed]
      exact (MvPolynomial.notMem_support_iff.mp (mt Finset.mem_preimage.mpr hb)).symm

theorem second_rows_weight {p d : ℕ} {Q : MvPolynomial (Fin 21) (SecondSlots k)}
    (h : ∀ b ∈ Q.support, ∀ i ∈ (Q.coeff b).support,
      Finsupp.weight (secondWeight p) i + Finsupp.weight (rawSide p) b = d) :
    ∀ b ∈ Q.support, Finsupp.weight (rawSide p) b ≤ d := by
  intro b hb
  obtain ⟨i,hi⟩ := MvPolynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hb)
  exact (Nat.le_add_left _ _).trans_eq (h b hb i hi)

#print axioms second_rows_exist
#print axioms second_rows_weight
end
end Buchi.S9
