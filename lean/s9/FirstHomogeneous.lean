import VerticalPairShift
import FlattenPair

/-! §9. Weighted homogenization in the first box. -/
open Polynomial
namespace Buchi.S9
noncomputable section
variable (k : Type) [Field k]

theorem unpack_origin_first (b : Bool) (j : Fin 22) :
    unpackPair k 21 (originSlot k 21 b j.val) = MvPolynomial.X (some (b,j)) := by
  have he := unpack_flatten k 21 (MvPolynomial.X (some (b,j)))
  simpa [flattenPair, dehomAtOne] using he

theorem flatten_unpack_first (f : PairSlots k 21) :
    flattenPair k 21 (unpackPair k 21 f) = f := by
  suffices (flattenPair k 21).comp (unpackPair k 21) = RingHom.id _ from DFunLike.congr_fun this f
  apply pair_ext
  · intro a
    simp [pairC, unpackPair, flattenPair]
  · intro b j hj
    change flattenPair k 21 (unpackPair k 21 (originSlot k 21 b j)) = _
    rw [unpack_origin_first k b ⟨j,Nat.lt_succ_of_le hj⟩]
    simp [flattenPair]

variable {k} (p : ℕ)

theorem first_unpack_degree (f : PairSlots k 21) (d : ℕ)
    (hf : (pairScale k 21 p f).natDegree ≤ d) :
    ∀ e ∈ (unpackPair k 21 f).support, Finsupp.weight (hWeight p) e ≤ d := by
  have he : (slotScale C (hWeight p)).comp (unpackPair k 21) =
      (mapRingHom (unpackPair k 21)).comp (pairScale k 21 p) := by
    apply pair_ext
    · intro a
      simp [pairScale, pairC, unpackPair, slotScale, rawScale]
    · intro b j hj
      simp only [RingHom.comp_apply, coe_mapRingHom, origin_scale, Polynomial.map_mul,
        Polynomial.map_pow, map_X, map_C]
      rw [unpack_origin_first k b ⟨j,Nat.lt_succ_of_le hj⟩]
      simp [slotScale, hWeight, rawWt]
  have hdeg : (slotScale C (hWeight p) (unpackPair k 21 f)).natDegree ≤ d := by
    rw [show slotScale C (hWeight p) (unpackPair k 21 f) = _ from DFunLike.congr_fun he f]
    exact natDegree_map_le.trans hf
  intro e he
  by_contra! h
  have hz := coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt h)
  have hcoeff := slotScale_coeff C (hWeight p) (unpackPair k 21 f) e
    (Finsupp.weight (hWeight p) e)
  rw [hz, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_C_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp he (by simpa using hcoeff.symm)

/-- Pad each monomial to the requested weight with powers of z. -/
theorem first_homogeneous (f : PairSlots k 21) (d : ℕ)
    (hf : (pairScale k 21 p f).natDegree ≤ d) :
    ∃ H : BoxSlots k 21, MvPolynomial.IsWeightedHomogeneous (hWeight p) H d ∧
      flattenPair k 21 H = f := by
  let g := unpackPair k 21 f
  let w (e : Option (Increments 21) →₀ ℕ) := Finsupp.weight (hWeight p) e
  let z : BoxSlots k 21 := MvPolynomial.X none
  have hz : MvPolynomial.IsWeightedHomogeneous (hWeight p) z 1 :=
    MvPolynomial.isWeightedHomogeneous_X k (hWeight p) none
  refine ⟨∑ e ∈ g.support, MvPolynomial.monomial e (g.coeff e) * z^(d - w e), ?_, ?_⟩
  · apply MvPolynomial.IsWeightedHomogeneous.sum
    intro e he
    have hle : w e ≤ d := first_unpack_degree p f d hf e he
    have hm : MvPolynomial.IsWeightedHomogeneous (hWeight p)
        (MvPolynomial.monomial e (g.coeff e)) (w e) :=
      MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl
    simpa only [smul_eq_mul, mul_one, Nat.add_sub_of_le hle] using hm.mul (hz.pow (d-w e))
  · have h1 : flattenPair k 21 z = 1 := by simp [z, flattenPair]
    simp only [map_sum, map_mul, map_pow, h1, one_pow, mul_one]
    rw [← map_sum, ← g.as_sum]
    exact flatten_unpack_first k f


#print axioms first_homogeneous
end
end Buchi.S9
