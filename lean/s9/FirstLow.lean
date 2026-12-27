import FirstHomogeneous
import LowHomRows

/-! §9. A single family of charged homogeneous generators handles every
low coefficient in the first box. -/
open MvPolynomial
namespace Buchi.S9

abbrev ChargedIndex (p z : ℕ) :=
  {i : Increments 21 →₀ ℕ // wt p i ≤ z * p^21}

theorem raw_side_le_joint (p : ℕ) (a : Increments 21 →₀ ℕ) (b : Fin 21 →₀ ℕ) :
    Finsupp.weight (rawSide p) b ≤
      Finsupp.weight (fun j : Both 21 => rawWt p j.2) (Iterated.jointIndex a b) := by
  have hinj : Function.Injective (fun i : Fin 21 => (true,true,i.succ)) := by
    intro i j h
    exact Fin.succ_injective _ (congrArg (fun t => t.2.2) h)
  rw [Iterated.jointIndex, map_add]
  apply le_trans _ (Nat.le_add_left _ _)
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj]
  exact le_rfl

theorem first_low_family {k : Type} [Field k] (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Increments 21) k) (z D : ℕ)
    (hf : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ D) :
    ∃ (U : ChargedIndex p (z+reserve9) → BoxSlots k 21)
      (u : ChargedIndex p (z+reserve9) → ℕ),
      (∀ i, flattenPair k 21 (U i) = (pairShift k 21 p f).coeff i.val) ∧
      (∀ i, IsWeightedHomogeneous (hWeight p) (U i) (u i)) ∧
      ∀ (a : ChargedIndex p z) (b : Fin 21 →₀ ℕ),
        Finsupp.weight (rawSide p) b ≤ reserve9 * p^21 →
        ∀ G : BoxSlots k 21,
          IsWeightedHomogeneous (hWeight p) G (D - Finsupp.weight (rawSide p) b) →
          flattenPair k 21 G = (Iterated.twice k 21 p f).coeff (Iterated.jointIndex a.val b) →
          G ∈ Ideal.span (Set.range U) := by
  let u := fun i : Increments 21 →₀ ℕ => D - Finsupp.weight (rawWt p) i
  choose U hu hflat using fun i =>
    first_homogeneous p _ (u i) (pair_degree k 21 p f D hf i)
  refine ⟨fun i => U i.val, fun i => u i.val, fun i => hflat i.val, fun i => hu i.val, ?_⟩
  intro a b hb G hg hG
  refine Iterated.low_homogeneous p f U u _ G _ z a.property hb hg hG ?_
  intro i _ hi he
  refine ⟨Ideal.subset_span ⟨⟨i,hi⟩,rfl⟩, hu i, ?_, hflat i⟩
  exact Nat.sub_le_sub_left ((raw_side_le_joint p a.val b).trans_eq he.symm) D

#print axioms first_low_family
end Buchi.S9
