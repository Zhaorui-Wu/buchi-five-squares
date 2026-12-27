import PlaceConjugate
open NumberField
noncomputable section
namespace Buchi.S4.Window.NF

variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] [IsAlgClosed E]

/-- Average over embeddings. This preserves every local statistic from
the base field, even if the determinant lives in a larger field. -/
theorem transport (s₀ : Finset (FinitePlace K)) (d : E) (hd : d ≠ 0) (b : ℕ) (hb : b ≠ 0) :
    ∃ (s : Finset (FinitePlace K)), s₀ ⊆ s ∧
    ∃ (ι : Type) (t : Finset ι) (V : ι → AbsoluteValue E ℝ) (a : ι → ℝ) (u : ι → Place K),
    (∀ i ∈ t, arch (u i) = true → ∀ z : ℤ, V i (z:E) = z.natAbs) ∧
    (∀ i ∈ t, arch (u i) = false → IsNonarchimedean (V i)) ∧
    (∀ i ∈ t, 0 ≤ a i) ∧
    (∑ i ∈ t, a i * (if arch (u i) then (1:ℝ) else 0) = 1) ∧
    (∑ i ∈ t, a i * Real.log (V i d) = 0) ∧
    (∑ i ∈ t, a i * Real.log (V i (b:E)) = 0) ∧
    (∀ i x, V i (algebraMap K E x) = v (u i) x) ∧
    ∀ g : Place K → ℝ, ∑ i ∈ t, a i * g (u i) = ∑ p ∈ packet s, weight p * g p := by
  classical
  obtain ⟨I,fi,ni,N,hN,V,hv,hu,hlog⟩ := conjugate (K := K) d hd
  obtain ⟨s₁,hsN,hsb,_⟩ := cover (fun _ : Unit => N) N b
  let s := s₀ ∪ s₁
  have h₁ : s₁ ⊆ s := Finset.subset_union_right
  let m : ℝ := Fintype.card I
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let t := packet s ×ˢ (Finset.univ : Finset I)
  let a (i : Place K × I) := weight i.1 / m
  have avg (g : Place K → ℝ) :
      ∑ i ∈ t, a i * g i.1 = ∑ p ∈ packet s, weight p * g p := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ _i : I, weight p / m * g p) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change m * (weight p / m * g p) = _
    rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']
  refine ⟨s, Finset.subset_union_left, Place K × I, t, Function.uncurry V, a, Prod.fst,
    ?_, fun i _ => hu i.1 i.2, fun i _ => div_nonneg (weight_nonneg _) hm.le,
    (avg _).trans (normalized s), ?_, ?_, fun i => hv i.1 i.2, avg⟩
  · intro i _ hi z
    rw [← map_intCast (algebraMap K E)]
    exact (hv i.1 i.2 _).trans (arch_norm _ hi z)
  · rw [Finset.sum_product]
    have h := formula N hN (s := s) (fun _ h => h₁ (hsN h))
    calc
      _ = (∑ p ∈ packet s, weight p * Real.log (v p N)) / m := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro p _
        change ∑ i : I, weight p / m * Real.log (V p i d) = _
        rw [← Finset.mul_sum, hlog, div_mul_eq_mul_div]
      _ = 0 := by rw [h, zero_div]
  · have eq (i : Place K × I) : Function.uncurry V i (b : E) = v i.1 (b : K) := by
      rw [← map_natCast (algebraMap K E)]
      exact hv i.1 i.2 _
    simp_rw [eq]
    exact (avg (fun p => Real.log (v p (b:K)))).trans
      (formula _ (by exact_mod_cast hb) (fun _ h => h₁ (hsb h)))

#print axioms transport
end Buchi.S4.Window.NF
