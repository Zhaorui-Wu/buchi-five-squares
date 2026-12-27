import FlowShift

open MvPolynomial
open scoped Ring
namespace Buchi.S7
noncomputable section
variable {R : Type} [CommRing R]

def flowB (Y : Fin 5 → R) : R := ∏ i ∈ positive, Y i

def flowCoeff (T S : R) (Y : Fin 5 → R) (m : ℕ) : R :=
  (m.factorial : R)⁻¹ʳ * eval (flowPoint T S Y) ((flowD R)^[m] (X (some none)))

theorem flowCoeff_zero (T S : R) (Y : Fin 5 → R) : flowCoeff T S Y 0 = S := by
  simp [flowCoeff, flowPoint]

theorem flowCoeff_one (T S : R) (Y : Fin 5 → R) : flowCoeff T S Y 1 = flowB Y := by
  rw [flowCoeff,Function.iterate_one,flowD_S]
  simp [flowB,rootVar,flowPoint]

/-- The full remainder uses only the orders 2 through 21. -/
theorem flow_linear (T S : R) (Y : Fin 5 → R) (t : R) :
    flowAt T S Y t (some none) =
      S + flowB Y * t + t^2 * ∑ j ∈ Finset.range 20, flowCoeff T S Y (j+2) * t^j := by
  change ∑ i ∈ Finset.range (21+1), flowCoeff T S Y i * t^i = _
  rw [Finset.sum_range_succ',Finset.sum_range_succ',flowCoeff_zero,flowCoeff_one,
    pow_zero,pow_one,mul_one,Finset.mul_sum]
  have he (j : ℕ) : flowCoeff T S Y (j+1+1) * t^(j+1+1) =
      t^2 * (flowCoeff T S Y (j+2) * t^j) := by
    change flowCoeff T S Y (j+2) * t^(j+2) = _
    rw [pow_add]
    ring
  simp_rw [he]
  ac_rfl

theorem flowW_map {A : Type} [CommRing A] (f : R →+* A) (T S : R) (i : Fin 5) :
    f (flowW T S i) = flowW (f T) (f S) i := by
  simp only [flowW,flowMark,map_prod,map_add,map_mul,map_pow,map_natCast]

theorem flowB_map {A : Type} [CommRing A] (f : R →+* A) (Y : Fin 5 → R) :
    f (flowB Y) = flowB (f ∘ Y) := by
  simp [flowB]

theorem flowW_ne_zero [IsDomain R] (T S : R) (hm : ∀ i, flowMark T S i ≠ 0) (i : Fin 5) :
    flowW T S i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => hm j

theorem flowB_ne_zero [IsDomain R] (Y : Fin 5 → R) (hy : ∀ i, Y i ≠ 0) :
    flowB Y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => hy j

private theorem flowW_first (T S : R) (Y : Fin 5 → R) (t : R) (i : Fin 5) :
    ∃ a, flowW T (flowAt T S Y t (some none)) i = flowW T S i + t*a := by
  let I := Ideal.span ({t} : Set R)
  have he : Ideal.Quotient.mk I (flowAt T S Y t (some none)) = Ideal.Quotient.mk I S := by
    have hz : Ideal.Quotient.mk I t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
    rw [flowAt,flow_base _ _ _ _ _ hz,eval_X]
    rfl
  have hd : t ∣ flowW T (flowAt T S Y t (some none)) i - flowW T S i := by
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
    change Ideal.Quotient.mk I _ = 0
    rw [map_sub,flowW_map,flowW_map,he,sub_self]
  obtain ⟨a,ha⟩ := hd
  exact ⟨a,sub_eq_iff_eq_add'.mp ha⟩

/-- The full first-order substitution, with every error term divisible
    by a quadratic product of increments. -/
theorem flow_tangent (T S : R) (Y : Fin 5 → R) (t η l : R) :
    ∃ a b c : R,
      shiftT T (flowAt T S Y t (some none)) η - T =
        -(flowW T S 1) * η - t*η*a ∧
      shiftS T (flowAt T S Y t (some none)) η l - S =
        flowW T S 1 * η + flowW T S 0 * l + flowB Y * t + t*η*a + t*l*b + t^2*c := by
  obtain ⟨a,ha⟩ := flowW_first T S Y t 1
  obtain ⟨b,hb⟩ := flowW_first T S Y t 0
  refine ⟨a,b,∑ j ∈ Finset.range 20, flowCoeff T S Y (j+2) * t^j,?_,?_⟩
  · rw [shiftT,ha]
    ring
  · rw [shiftS,ha,hb,flow_linear]
    ring

#print axioms flow_linear
#print axioms flow_tangent
end
end Buchi.S7
