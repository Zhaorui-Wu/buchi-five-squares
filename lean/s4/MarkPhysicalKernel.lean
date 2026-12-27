import Mathlib

open MvPolynomial
open scoped ENat
namespace Buchi.S4.Window
noncomputable section

variable {k R : Type} [Field k] [IsAlgClosed k] [Field R] [Algebra k R]

/-- A nonconstant pair satisfying an irreducible plane equation has
    exactly that equation as its relation ideal, over any field extension. -/
theorem markKernel {v : Fin 2 → R} {i : Fin 2}
    (hv : ∀ c : k, v i ≠ algebraMap k R c)
    {F : MvPolynomial (Fin 2) k} (hi : Irreducible F) (hf : aeval v F = 0) :
    RingHom.ker (aeval v : MvPolynomial (Fin 2) k →ₐ[k] R).toRingHom = Ideal.span {F} := by
  let I := Ideal.span ({F} : Set (MvPolynomial (Fin 2) k))
  let J := RingHom.ker (aeval v : MvPolynomial (Fin 2) k →ₐ[k] R).toRingHom
  have hI : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  have hJ : J.IsPrime := RingHom.ker_isPrime _
  have h0 : (⊥ : Ideal (MvPolynomial (Fin 2) k)) < I :=
    bot_lt_iff_ne_bot.mpr (fun h => hi.ne_zero (Ideal.span_singleton_eq_bot.mp h))
  have h1 : I ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show F ∈ J from hf))
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal J hJ.ne_top
  have h2 : J < M := by
    refine lt_of_le_of_ne hle fun he => ?_
    obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hM
    have hm : X i - C (x i) ∈ J := by
      rw [he,hx,mem_vanishingIdeal_singleton_iff]
      simp
    change aeval v (X i - C (x i)) = 0 at hm
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hm
    exact hv (x i) hm
  change J = I
  by_contra hne
  have hh := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have hh' := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne h1 (Ne.symm hne))
  have hh'' := Ideal.height_add_one_le_of_lt_of_isPrime h2
  have hm : (3:ℕ∞) ≤ M.height := calc
    (3:ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ I.height + 1 + 1 :=
      add_le_add_left (add_le_add_left ((add_le_add_left bot_le 1).trans hh) 1) 1
    _ ≤ J.height + 1 := add_le_add_left hh' 1
    _ ≤ M.height := hh''
  have h3 := (WithBot.coe_le_coe.mpr hm).trans M.height_le_ringKrullDim_of_isPrime
  norm_num [ringKrullDim_eq_zero_of_field, Nat.card_fin] at h3

#print axioms markKernel
end
end Buchi.S4.Window
