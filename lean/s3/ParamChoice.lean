import Mathlib

/-! The integer pencil in §3. Over an algebraic closure each distinct
root of the denominator forbids at most one parameter in 0,…,a. -/

open Polynomial
noncomputable section
namespace Buchi.S3.Param

variable {a : ℕ} {W U V : ℤ[X]}

def pencil (U V : ℤ[X]) (l : ℕ) := U + C (l:ℤ) * V

theorem pencil_degree (hU : U.natDegree ≤ a) (hV : V.natDegree ≤ a) (l : ℕ) :
    (pencil U V l).natDegree ≤ a :=
  natDegree_add_le_of_degree_le hU ((natDegree_C_mul_le _ _).trans hV)

local notation "K" => AlgebraicClosure ℚ

theorem choosePencil (hW : W ≠ 0) (hw : W.natDegree = a)
    (hb : ∀ z : K, aeval z W = 0 → aeval z U ≠ 0 ∨ aeval z V ≠ 0) :
    ∃ l : ℕ, l ≤ a ∧ ∀ z : K, aeval z W = 0 → aeval z (pencil U V l) ≠ 0 := by
  classical
  let f := algebraMap ℤ K
  let T := (W.map f).roots.toFinset
  let S := T.image (fun z => -aeval z U / aeval z V)
  have ht : T.card ≤ a :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hw.le))
  have hc : S.card < ((Finset.range (a+1)).image fun i : ℕ => (i:K)).card := by
    rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := K)), Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans ht)
  obtain ⟨b,hb',hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb'
  refine ⟨l, Nat.le_of_lt_succ (Finset.mem_range.mp hl), ?_⟩
  intro z hz he
  have hz' : z ∈ T := by
    rw [aeval_def, eval₂_eq_eval_map] at hz
    exact Multiset.mem_toFinset.mpr ((mem_roots
      ((Polynomial.map_ne_zero_iff f.injective_int).mpr hW)).mpr hz)
  unfold pencil at he
  rw [map_add, map_mul, aeval_C, map_natCast] at he
  by_cases hv : aeval z V = 0
  · apply (hb z hz).resolve_right (not_ne_iff.mpr hv)
    simpa [hv] using he
  apply hn
  refine Finset.mem_image.mpr ⟨z,hz',?_⟩
  rw [div_eq_iff hv]
  linear_combination -he

theorem res_ne (hW : W ≠ 0) (hw : W.natDegree = a) (hu : U.natDegree ≤ a)
    (hb : ∀ z : K, aeval z W = 0 → aeval z U ≠ 0) :
    W.resultant U a a ≠ 0 := by
  let f := algebraMap ℤ K
  have hn := (Polynomial.map_ne_zero_iff f.injective_int).mpr hW
  have hd : (W.map f).natDegree = a := (natDegree_map_eq_of_injective f.injective_int _).trans hw
  intro h
  have ht := congrArg f h
  rw [map_zero, ← resultant_map_map] at ht
  have he := resultant_eq_prod_eval (W.map f) (U.map f) a (natDegree_map_le.trans hu)
    (IsAlgClosed.splits _)
  rw [hd] at he
  rw [he, mul_eq_zero] at ht
  have hz := ht.resolve_left (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn))
  obtain ⟨z,hw',hu'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  apply hb z
  · rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots hn).mp hw'
  · rw [aeval_def, eval₂_eq_eval_map]
    exact hu'

#print axioms choosePencil
#print axioms res_ne
end Buchi.S3.Param
