import FirstHomogeneous
import FirstCut
import RepeatShift

/-! §9. The first-box rows combine an arbitrary previously selected
coefficient with a positive second-vector increment. -/
open Polynomial
namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime]

/-- Raw grading commutes with translation of both vectors in the nested ring. -/
theorem fullShift_comm (g : PairSlots k 21) :
    slotScale (pairScale k 21 p) (rawWt p) (fullShift k p g) =
      (pairScale k 21 p g).map (fullShift k p) := by
  suffices (slotScale (pairScale k 21 p) (rawWt p)).comp (fullShift k p) =
      (mapRingHom (fullShift k p)).comp (pairScale k 21 p) from DFunLike.congr_fun this g
  apply pair_ext
  · intro a
    have h : pairScale k 21 p (pairC k 21 a) = C (pairC k 21 a) := by
      simp [pairScale, pairC, rawScale]
    simp [slotScale, fullShift_ground, h]
  · intro b j hj
    have he := fullShift_origin k p b ⟨j,Nat.lt_succ_of_le hj⟩
    change fullShift k p (originSlot k 21 b j) = _ at he
    simp only [RingHom.comp_apply, coe_mapRingHom, origin_scale, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C, he]
    simpa [slotScale, pairShift, rawWt] using
      pair_comm k 21 p (MvPolynomial.X (b,⟨j,Nat.lt_succ_of_le hj⟩))

/-- Positive-weight coefficients cannot survive above the original degree.
This also rules out nonzero constants at an overweight increment. -/
theorem fullShift_support (g : PairSlots k 21) (d : ℕ)
    (hg : (pairScale k 21 p g).natDegree ≤ d) :
    ∀ I ∈ (fullShift k p g).support, Finsupp.weight (rawWt p) I ≤ d := by
  let G := fullShift k p g
  have hdeg : (slotScale (pairScale k 21 p) (rawWt p) G).natDegree ≤ d := by
    rw [show G = _ from rfl, fullShift_comm]
    exact natDegree_map_le.trans hg
  intro I hI
  by_contra! h
  have hz : pairScale k 21 p (G.coeff I) = 0 := by
    apply Polynomial.ext
    intro j
    have he := slotScale_coeff (pairScale k 21 p) (rawWt p) G I
      (j + Finsupp.weight (rawWt p) I)
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega)), coeff_X_pow_mul] at he
    simpa using he.symm
  have he : (pairScale k 21 p (G.coeff I)).eval 1 = G.coeff I :=
    raw_at_one _ 21 p (raw_at_one C 21 p (fun _ => eval_C)) _
  rw [hz, eval_zero] at he
  exact MvPolynomial.mem_support_iff.mp hI he.symm

theorem first_rows_exist (f : MvPolynomial (Increments 21) k) (a : Increments 21 →₀ ℕ)
    (d : ℕ) (hf : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ d) :
    ∃ Q : MvPolynomial (Fin 21) (BoxSlots k 21),
      (∀ b ∈ Q.support, ∀ i ∈ (Q.coeff b).support,
        Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b = d) ∧
      (∀ b, flattenPair k 21 (Q.coeff b) =
        (Iterated.twice k 21 p f).coeff (Iterated.jointIndex a b)) := by
  classical
  let e : Fin 21 → Increments 21 := fun i => (true,i.succ)
  have he : Function.Injective e :=
    fun _ _ h => Fin.succ_injective _ (congrArg Prod.snd h)
  have hw (b : Fin 21 →₀ ℕ) :
      Finsupp.weight (rawWt p) (b.mapDomain e) = Finsupp.weight (rawSide p) b := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj he]
    rfl
  let g := (pairShift k 21 p f).coeff a
  let G := fullShift k p g
  have hg : (pairScale k 21 p g).natDegree ≤ d :=
    (pair_degree k 21 p f d hf a).trans (Nat.sub_le _ _)
  have hd (b : Fin 21 →₀ ℕ) :
      (pairScale k 21 p (G.coeff (b.mapDomain e))).natDegree ≤
        d - Finsupp.weight (rawSide p) b := by
    rw [← hw]
    apply slotScale_coeff_bound
    rw [show G = _ from rfl, fullShift_comm]
    exact natDegree_map_le.trans hg
  choose H hhom hflat using fun b => first_homogeneous p _ _ (hd b)
  let s := G.support.preimage (Finsupp.mapDomain e) (Finsupp.mapDomain_injective he).injOn
  let Q : MvPolynomial (Fin 21) (BoxSlots k 21) :=
    ∑ b ∈ s, MvPolynomial.monomial b (H b)
  have hcoeff (b) : Q.coeff b = if b ∈ s then H b else 0 := by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨Q, ?_, ?_⟩
  · intro b hb i hi
    have hbs : b ∈ s := by
      by_contra hn
      exact MvPolynomial.mem_support_iff.mp hb (by rw [hcoeff, ite_eq_right hn])
    have hbd : Finsupp.weight (rawSide p) b ≤ d := by
      rw [← hw]
      exact fullShift_support p g d hg _ (Finset.mem_preimage.mp hbs)
    rw [hcoeff, ite_eq_left hbs] at hi
    rw [hhom b (MvPolynomial.mem_support_iff.mp hi), Nat.sub_add_cancel hbd]
  · intro b
    have hrep : G.coeff (b.mapDomain e) =
        (Iterated.twice k 21 p f).coeff (Iterated.jointIndex a b) := by
      rw [show G = fullShift k p ((pairShift k 21 p f).coeff a) from rfl,
        repeat_shift, ← Finsupp.mapDomain_comp]
      rfl
    rw [← hrep, hcoeff]
    split_ifs with hb
    · exact hflat b
    · rw [map_zero]
      exact (MvPolynomial.notMem_support_iff.mp (mt Finset.mem_preimage.mpr hb)).symm

#print axioms first_rows_exist
end
end Buchi.S9
