import FlattenPair
import ContractBox

open Polynomial
namespace Buchi.S9
noncomputable section

/-- In order: z, v, x, and the 21 positive slots Z. -/
abbrev SecondIdx := Option (Option (Option (Fin 21)))
abbrev SecondSlots (k : Type) [Field k] := MvPolynomial SecondIdx k

def secondWeight (p : ℕ) : SecondIdx → ℕ
  | none => 1
  | some none => p^21
  | some (some none) => 1
  | some (some (some j)) => p^(j.val+1)

def secondRetained : Set SecondIdx :=
  {i | ∀ j, i ≠ some (some (some j))}

variable (k : Type) [Field k]

def flattenSecond : SecondSlots k →+* (Slots k 21)[X] :=
  MvPolynomial.eval₂Hom (C.comp (MvPolynomial.C.comp C)) (fun
    | none => 1
    | some none => X
    | some (some none) => C (MvPolynomial.C X)
    | some (some (some j)) => C (MvPolynomial.X j))

def unpackSecond : (Slots k 21)[X] →+* SecondSlots k :=
  eval₂RingHom (MvPolynomial.eval₂Hom
    (eval₂RingHom MvPolynomial.C (MvPolynomial.X (some (some none))))
    (fun i => MvPolynomial.X (some (some (some i))))) (MvPolynomial.X (some none))

theorem unpack_flatten_second (G : SecondSlots k) :
    unpackSecond k (flattenSecond k G) = dehomAtOne none G := by
  suffices (unpackSecond k).comp (flattenSecond k) = (dehomAtOne none).toRingHom from
    DFunLike.congr_fun this G
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    simp [flattenSecond, unpackSecond, dehomAtOne]
  · rintro (_|(_|(_|i))) <;> simp [flattenSecond, unpackSecond, dehomAtOne]

theorem flatten_second_retained (G : SecondSlots k)
    (hs : G ∈ MvPolynomial.supported k secondRetained) :
    flattenSecond k G = ((flattenSecond k G).map MvPolynomial.constantCoeff).map
      MvPolynomial.C := by
  let π : (Slots k 21)[X] →+* (Slots k 21)[X] :=
    (mapRingHom MvPolynomial.C).comp (mapRingHom MvPolynomial.constantCoeff)
  change flattenSecond k G = (π.comp (flattenSecond k)) G
  apply MvPolynomial.hom_congr_vars _ _ rfl
  · apply RingHom.ext
    intro r
    simp [flattenSecond, π]
  · rintro (_|(_|(_|i))) h _ <;> try simp [flattenSecond, π]
    exact (MvPolynomial.mem_supported.mp hs h i rfl).elim

/-- Raw grading of x,Z,v is the pair grading after substituting v = y^P. -/
def secondScale (p : ℕ) : (Slots k 21)[X] →+* (PairSlots k 21)[X] :=
  ((pairScale k 21 p).comp MvPolynomial.C).comp (expand _ (p^21)).toRingHom

theorem secondScale_apply (p : ℕ) (f : (Slots k 21)[X]) :
    secondScale k p f = pairScale k 21 p (MvPolynomial.C (expand _ (p^21) f)) := rfl

theorem flatten_second_degree (p : ℕ) (A : SecondSlots k) (d : ℕ)
    (ha : MvPolynomial.IsWeightedHomogeneous (secondWeight p) A d) :
    (secondScale k p (flattenSecond k A)).natDegree ≤ d := by
  let ψ := (secondScale k p).comp (flattenSecond k)
  have ho (b : Bool) (j : ℕ) :
      (pairScale k 21 p (originSlot k 21 b j)).natDegree ≤ p^j := by
    rw [origin_scale]
    exact (natDegree_mul_C_le _ _).trans (natDegree_X_pow_le _)
  have hx (i : SecondIdx) : (ψ (MvPolynomial.X i)).natDegree ≤ secondWeight p i := by
    rcases i with _|(_|(_|j))
    · simp [ψ,flattenSecond,secondWeight]
    · simpa [ψ, flattenSecond, secondScale_apply, secondWeight, originSlot, coords]
        using natDegree_pow_le_of_le (p^21) (ho true 0)
    · simpa [ψ, flattenSecond, secondScale_apply, secondWeight, originSlot, coords]
        using ho false 0
    · simpa [ψ, flattenSecond, secondScale_apply, secondWeight, originSlot, coords, j.isLt]
        using ho false (j.val+1)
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
    | zero => simp [ψ, flattenSecond, secondScale_apply, pairScale, rawScale]
    | single_add i j e _ _ ih =>
      rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add,
        Finsupp.weight_single, smul_eq_mul]
      exact natDegree_mul_le_of_le (natDegree_pow_le_of_le j (hx i)) ih

variable {k} {J : Type}

/-- The second contraction gives a single plane Q, nonzero modulo C_*,
    together with its unreduced representation and multiplier bounds. -/
theorem witness_second (p : ℕ) (F : k[X][X])
    (hf : Prime (F.map (MvPolynomial.C : k[X] →+* Slots k 21)))
    (H : SecondSlots k) (c : ℕ) (U : J → SecondSlots k) (u : J → ℕ) (n : ℕ)
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous (secondWeight p) H c)
    (hCF : flattenSecond k H = F.map MvPolynomial.C)
    (hw : Witness (secondWeight p) secondRetained H c U u n) :
    ∃ (Q : k[X][X]) (s : Finset J) (A : J → (Slots k 21)[X]) (W : (Slots k 21)[X]),
      ¬ F ∣ Q ∧
      Q.map MvPolynomial.C = (∑ i ∈ s, A i * flattenSecond k (U i)) +
        F.map MvPolynomial.C * W ∧
      (secondScale k p (Q.map MvPolynomial.C)).natDegree ≤ n ∧
      (∀ i, (secondScale k p (A i)).natDegree ≤ n-u i) ∧
      (secondScale k p W).natDegree ≤ n-c := by
  obtain ⟨G,s,A,B,hn,hs,hg,he,ha,hb,_⟩ := hw
  let Q := (flattenSecond k G).map MvPolynomial.constantCoeff
  have hQ : Q.map MvPolynomial.C = flattenSecond k G :=
    (flatten_second_retained k G hs).symm
  have hx : ¬ H ∣ MvPolynomial.X none := by
    intro hd
    have h := map_dvd (flattenSecond k) hd
    rw [hCF, show flattenSecond k (MvPolynomial.X none) = 1 by simp [flattenSecond]] at h
    exact hf.not_isUnit (isUnit_iff_dvd_one.mpr h)
  refine ⟨Q,s,fun i => flattenSecond k (A i),flattenSecond k B,?_,?_,?_,
    fun i => flatten_second_degree k p _ _ (ha i).1,flatten_second_degree k p _ _ hb⟩
  · intro hd
    have hd' : F.map MvPolynomial.C ∣ Q.map (MvPolynomial.C : k[X] →+* Slots k 21) :=
      map_dvd (mapRingHom MvPolynomial.C) hd
    rw [← hCF, hQ] at hd'
    have h := map_dvd (unpackSecond k) hd'
    rw [unpack_flatten_second, unpack_flatten_second] at h
    exact dehomAtOne_not_dvd none rfl hC hg hc hn hx h
  · rw [hQ, he, map_add, map_sum, map_mul, hCF, mul_comm _ (F.map _)]
    simp only [map_mul]
  · rw [hQ]
    exact flatten_second_degree k p _ _ hg

#print axioms witness_second

end
end Buchi.S9
