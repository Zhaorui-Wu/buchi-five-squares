import DoubleWitt
import Dehomogenize

open Polynomial
namespace Buchi.S9
noncomputable section

abbrev BoxSlots (k : Type) [Field k] (m : ℕ) := MvPolynomial (Option (Increments m)) k

def hWeight {m : ℕ} (p : ℕ) : Option (Increments m) → ℕ
  | none => 1
  | some i => rawWt p i

/-- Retain z, the first vector, and the second base variable y. -/
def retained (m : ℕ) : Set (Option (Increments m)) :=
  {i | ∀ b j, i = some (b,j) → b = false ∨ j.val = 0}

variable (k : Type) [Field k] (m : ℕ)

/-- Set z=1 and read the remaining homogeneous variables in the two nested vectors. -/
def flattenPair : BoxSlots k m →+* PairSlots k m :=
  MvPolynomial.eval₂Hom (pairC k m) (fun
    | none => 1
    | some i => originSlot k m i.1 i.2.val)

def unpackPair : PairSlots k m →+* BoxSlots k m :=
  let v : Bool → Fin (m+1) → BoxSlots k m := fun b j => MvPolynomial.X (some (b,j))
  let u : Slots k m →+* BoxSlots k m :=
    MvPolynomial.eval₂Hom (eval₂RingHom MvPolynomial.C (v false 0))
      (fun i => v false i.succ)
  MvPolynomial.eval₂Hom (eval₂RingHom u (v true 0)) (fun i => v true i.succ)

theorem unpack_flatten (G : BoxSlots k m) :
    unpackPair k m (flattenPair k m G) = dehomAtOne none G := by
  suffices (unpackPair k m).comp (flattenPair k m) = (dehomAtOne none).toRingHom from
    DFunLike.congr_fun this G
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    simp [flattenPair, unpackPair, pairC, dehomAtOne]
  · rintro (_|⟨b,j⟩)
    · simp [flattenPair, dehomAtOne]
    cases j using Fin.cases with
    | zero => cases b <;> simp [flattenPair, unpackPair, originSlot, coords, dehomAtOne]
    | succ j => cases b <;>
        simp [flattenPair, unpackPair, originSlot, coords, j.isLt, dehomAtOne]

theorem flatten_retained (G : BoxSlots k m)
    (hs : G ∈ MvPolynomial.supported k (retained m)) :
    flattenPair k m G = MvPolynomial.C (MvPolynomial.constantCoeff (flattenPair k m G)) := by
  let π : PairSlots k m →+* PairSlots k m := MvPolynomial.C.comp MvPolynomial.constantCoeff
  change flattenPair k m G = (π.comp (flattenPair k m)) G
  apply MvPolynomial.hom_congr_vars _ _ rfl
  · apply RingHom.ext
    intro r
    simp [flattenPair, pairC, π]
  · rintro (_|⟨b,j⟩) h _
    · simp [flattenPair,π]
    rcases MvPolynomial.mem_supported.mp hs h b j rfl with hb|hj
    · simp [flattenPair,π,originSlot,hb]
    · cases b <;> simp [flattenPair,π,originSlot,hj,coords]

theorem flatten_degree (p : ℕ) (A : BoxSlots k m) (d : ℕ)
    (ha : MvPolynomial.IsWeightedHomogeneous (hWeight p) A d) :
    (pairScale k m p (flattenPair k m A)).natDegree ≤ d := by
  let ψ := (pairScale k m p).comp (flattenPair k m)
  have hx (i : Option (Increments m)) : (ψ (MvPolynomial.X i)).natDegree ≤ hWeight p i := by
    cases i with
    | none => simp [ψ,flattenPair,hWeight]
    | some i =>
      simp [ψ,flattenPair,origin_scale,hWeight,rawWt]
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  change (ψ A).natDegree ≤ d
  induction ha using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hp hq =>
    rw [map_add]
    exact natDegree_add_le_of_degree_le hp hq
  | monomial e b he =>
    rw [← he]
    clear he
    induction e using Finsupp.induction with
    | zero => simp [ψ, flattenPair, pairScale, rawScale, pairC]
    | single_add i j e _ _ ih =>
      rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add,
        Finsupp.weight_single, smul_eq_mul]
      exact natDegree_mul_le_of_le (natDegree_pow_le_of_le j (hx i)) ih

#print axioms unpack_flatten
#print axioms flatten_retained
#print axioms flatten_degree
end
end Buchi.S9
