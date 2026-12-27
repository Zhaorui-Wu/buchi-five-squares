import Mathlib

/-! A generator with prescribed initial Laurent expansion, without a
characteristic assumption. Such a parameter need not lie in the power
series ring, but is a generator of the same intermediate field. -/

open HahnSeries IntermediateField
open scoped Polynomial
open Polynomial (aeval aeval_eq_sum_range)
namespace Buchi.S3
noncomputable section

variable {k : Type*} [Field k]
local notation "L" => LaurentSeries k

private theorem param_const (c : k) :
    algebraMap k L c = single (0:ℤ) c := by
  rw [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_eq,ofPowerSeries_C]
  rfl

private theorem order_from_coeff {f : L} {m : ℤ} (hm : f.coeff m ≠ 0)
    (hl : ∀ i : ℤ, i < m → f.coeff i = 0) : f.order = m := by
  refine le_antisymm (order_le_of_coeff_ne_zero hm) (le_of_not_gt ?_)
  intro h
  have hz := coeff_order_eq_zero.mp (hl _ h)
  exact hm (by rw [hz,coeff_zero])

/-- Evaluation at a pole: the top-degree summand is the unique summand
of lowest Laurent order. -/
theorem param_aeval_order {t : L} (ht : t.order < 0) {P : k[X]} (hp : P ≠ 0) :
    (aeval t P).order = (P.natDegree:ℤ) * t.order := by
  have ht' : t ≠ 0 := fun h => by rw [h,order_zero] at ht; exact lt_irrefl _ ht
  have ho (i : ℕ) : (t ^ i).order = (i:ℤ) * t.order := by
    rw [order_pow,nsmul_eq_mul]
  apply order_from_coeff
  · rw [aeval_eq_sum_range,coeff_sum,
      Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · rw [Algebra.smul_def,param_const,coeff_single_zero_mul,← ho]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
        (mt coeff_order_eq_zero.mp (pow_ne_zero _ ht'))
    · intro i hi hne
      have hlt : (i:ℤ) < P.natDegree := by
        have := Finset.mem_range.mp hi
        omega
      rw [Algebra.smul_def,param_const,coeff_single_zero_mul,coeff_eq_zero_of_lt_order,mul_zero]
      rw [ho]
      exact mul_lt_mul_of_neg_right hlt ht
  · intro j hj
    rw [aeval_eq_sum_range,coeff_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hle : (i:ℤ) ≤ P.natDegree := by
      have := Finset.mem_range.mp hi
      omega
    rw [Algebra.smul_def,param_const,coeff_single_zero_mul,coeff_eq_zero_of_lt_order,mul_zero]
    rw [ho]
    exact hj.trans_le (mul_le_mul_of_nonpos_right hle ht.le)

private theorem param_sub (t : L) (c : k) :
    k⟮t - algebraMap k L c⟯ = k⟮t⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ?_)
  · exact sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)
  · have h := mem_adjoin_simple_self k (t - algebraMap k L c)
    simpa using add_mem h (IntermediateField.algebraMap_mem _ c)

private theorem param_inv (t : L) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ?_)
  · exact inv_mem (mem_adjoin_simple_self _ _)
  · simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

private theorem param_scale (t : L) (c : k) (hc : c ≠ 0) :
    k⟮algebraMap k L c⁻¹ * t⟯ = k⟮t⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ?_)
  · exact mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)
  · have h := mem_adjoin_simple_self k (algebraMap k L c⁻¹ * t)
    simpa only [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul] using
      mul_mem (IntermediateField.algebraMap_mem _ c) h

private theorem param_get_pole {t : L} (hx : single (1:ℤ) (1:k) ∈ k⟮t⟯) :
    ∃ u : L, k⟮u⟯ = k⟮t⟯ ∧ u.order < 0 := by
  let u := t - algebraMap k L (t.coeff 0)
  have hu : k⟮u⟯ = k⟮t⟯ := param_sub t _
  have hn : u ≠ 0 := by
    intro h
    rw [← hu,h,adjoin_zero] at hx
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hx
    have h1 := congrArg (fun f : L => f.coeff 1) hc
    simp [param_const] at h1
  have ho : u.order ≠ 0 := by
    intro h
    apply hn
    apply coeff_order_eq_zero.mp
    rw [h]
    simp [u,coeff_sub,param_const]
  rcases lt_or_gt_of_ne ho with h | h
  · exact ⟨u,hu,h⟩
  · refine ⟨u⁻¹,(param_inv u).trans hu,?_⟩
    have hmul := order_mul hn (inv_ne_zero hn)
    rw [mul_inv_cancel₀ hn,order_one] at hmul
    omega

/-- The existence of X in k(t) makes the gap between orders exactly one. -/
theorem param_order_simple {t : L} (ht : t.order < 0) (hx : single (1:ℤ) (1:k) ∈ k⟮t⟯) :
    t.order = -1 := by
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff k _).mp hx
  have hs : single (1:ℤ) (1:k) ≠ 0 := single_ne_zero one_ne_zero
  have hq : aeval t q ≠ 0 := fun he => hs (by rw [h,he,div_zero])
  have he := (eq_div_iff hq).mp h
  have hp : p ≠ 0 := by
    intro hp
    rw [hp,map_zero] at he
    exact mul_ne_zero hs hq he
  have hq' : q ≠ 0 := fun e => hq (by rw [e,map_zero])
  have hh := congrArg (fun x : L => x.order) he
  change (single (1:ℤ) (1:k) * aeval t q).order = (aeval t p).order at hh
  rw [order_mul hs hq,order_single one_ne_zero,param_aeval_order ht hq',
    param_aeval_order ht hp] at hh
  have hd : t.order ∣ 1 := by
    refine ⟨(p.natDegree:ℤ) - q.natDegree,?_⟩
    linear_combination hh
  have ha := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hd)
  rw [abs_of_neg ht] at ha
  omega

/-- Fix the affine ambiguity of a generator having a simple pole. -/
theorem param_normalize_simple {u : L} (hu : u.order = -1) :
    ∃ r : L, k⟮r⟯ = k⟮u⟯ ∧ r.order = -1 ∧ r.coeff (-1) = 1 ∧ r.coeff 0 = 0 := by
  have hn : u ≠ 0 := fun he => by rw [he,order_zero] at hu; omega
  have hc : u.coeff (-1) ≠ 0 := by
    rw [← hu]
    exact mt coeff_order_eq_zero.mp hn
  let r := algebraMap k L (u.coeff (-1))⁻¹ * (u - algebraMap k L (u.coeff 0))
  have hm : r.coeff (-1) = 1 := by
    simp [r,param_const,coeff_sub,inv_mul_cancel₀ hc]
  refine ⟨r,(param_scale _ _ hc).trans (param_sub u _),?_,hm,?_⟩
  · refine order_from_coeff (hm.trans_ne one_ne_zero) ?_
    intro i hi
    have hi0 : i ≠ 0 := by omega
    have hiu : i < u.order := by omega
    simp [r,param_const,coeff_sub,hi0,coeff_eq_zero_of_lt_order hiu]
  · simp [r,param_const,coeff_sub]

/-- A simple intermediate field of Laurent series containing X admits
a generator whose Laurent expansion starts X⁻¹ + O(X). -/
theorem param_normalize {S : IntermediateField k L} {t : L}
    (ht : k⟮t⟯ = S) (hx : single (1:ℤ) (1:k) ∈ S) :
    ∃ r : L, k⟮r⟯ = S ∧ r.order = -1 ∧ r.coeff (-1) = 1 ∧ r.coeff 0 = 0 := by
  subst S
  obtain ⟨u,hu,ho⟩ := param_get_pole hx
  rw [← hu] at hx ⊢
  exact param_normalize_simple (param_order_simple ho hx)

#print axioms param_normalize
end
end Buchi.S3
