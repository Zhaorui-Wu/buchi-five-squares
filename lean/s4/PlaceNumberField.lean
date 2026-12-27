import WindowRaw
open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF
variable {K : Type} [Field K] [NumberField K]

/-- Both kinds of places use the absolute normalization by [K:ℚ]. -/
abbrev Place (K : Type) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

def v : Place K → AbsoluteValue K ℝ := Sum.elim Subtype.val Subtype.val

def arch : Place K → Bool := Sum.elim (fun _ => true) (fun _ => false)

def weight : Place K → ℝ := Sum.elim
  (fun p => (p.mult : ℝ) / finrank ℚ K) (fun _ => 1 / (finrank ℚ K : ℝ))

def packet (s : Finset (FinitePlace K)) : Finset (Place K) :=
  Finset.univ.disjSum s

theorem normalized (s : Finset (FinitePlace K)) :
    ∑ p ∈ packet s, weight p * (if arch p then (1:ℝ) else 0) = 1 := by
  have hp : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos (R := ℚ) (M := K)
  simp only [packet, Finset.sum_disjSum, arch, weight, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, Finset.sum_const_zero, add_zero,
    ← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hp.ne']

theorem weight_nonneg (p : Place K) : 0 ≤ weight p := by
  cases p <;> simp only [weight, Sum.elim_inl, Sum.elim_inr] <;> positivity

theorem arch_norm (p : Place K) (hp : arch p = true) (z : ℤ) : v p (z : K) = z.natAbs := by
  cases p with
  | inl p =>
    change p (z : K) = _
    rw [InfinitePlace.map_intCast]
    rw [Int.norm_eq_abs, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  | inr p => cases hp

theorem ultra (p : Place K) (hp : arch p = false) : IsNonarchimedean (v p) := by
  cases p with
  | inl p => cases hp
  | inr p => exact FinitePlace.add_le p

theorem sum_packet (s : Finset (FinitePlace K)) (g : AbsoluteValue K ℝ → ℝ) :
    ∑ p ∈ packet s, weight p * g (v p) =
    ((∑ p : InfinitePlace K, (p.mult:ℝ) * g p.val) +
      ∑ p ∈ s, g p.val) / finrank ℚ K := by
  simp only [packet, Finset.sum_disjSum, weight, v, Sum.elim_inl, Sum.elim_inr,
    div_mul_eq_mul_div, one_mul, ← Finset.sum_div, add_div]
  rfl

/-- The only finite support needed for the product formula is the set
of places where the given nonzero element does not have absolute value 1. -/
def support (x : K) : Set (FinitePlace K) := {p | x ≠ 0 ∧ p x ≠ 1}

theorem finite_support (x : K) : (support x).Finite := by
  by_cases hx : x = 0
  · simp [support, hx]
  exact (FinitePlace.hasFiniteMulSupport hx).subset (fun p hp => hp.2)

theorem formula (x : K) (hx : x ≠ 0) {s : Finset (FinitePlace K)}
    (hs : support x ⊆ (s : Set (FinitePlace K))) :
    ∑ p ∈ packet s, weight p * Real.log (v p x) = 0 := by
  have eq := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun p hp => hs ⟨hx,hp⟩)] at eq
  have h := congrArg Real.log eq
  have hp (p : InfinitePlace K) : p x ≠ 0 := (map_ne_zero _).mpr hx
  have hf (p : FinitePlace K) : p x ≠ 0 := (map_ne_zero _).mpr hx
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hp p))
    (Finset.prod_ne_zero_iff.mpr fun p _ => hf p),
    Real.log_prod (fun p _ => pow_ne_zero _ (hp p)), Real.log_prod (fun p _ => hf p),
    Real.log_one] at h
  simp only [Real.log_pow] at h
  rw [sum_packet s (fun a => Real.log (a x))]
  exact (congrArg (fun t : ℝ => t / finrank ℚ K) h).trans (zero_div _)

/-- The same normalization computes exactly the project height, with
no residual degree factor. -/
theorem height (x : K) {s : Finset (FinitePlace K)}
    (hs : support x ⊆ (s : Set (FinitePlace K))) :
    ∑ p ∈ packet s, weight p * Real.log (max 1 (v p x)) = absoluteLogHeight x := by
  rw [sum_packet s (fun a => Real.log (max 1 (a x))), absoluteLogHeight, NumberField.logHeight₁_eq]
  simp only [Real.posLog_eq_log_max_one (apply_nonneg _ _)]
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
  · rfl
  · intro p hp
    apply hs
    change Real.log (max 1 (p x)) ≠ 0 at hp
    exact ⟨fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩

/-- Choose finitely many nonarchimedean places for all quantities in
one computation. Infinite places are always included by packet. -/
theorem cover {ι : Type} [Finite ι] (g : ι → K) (x y : K) :
    ∃ s : Finset (FinitePlace K), support x ⊆ (s : Set (FinitePlace K)) ∧
      support y ⊆ (s : Set (FinitePlace K)) ∧ ∀ i, support (g i) ⊆ (s : Set (FinitePlace K)) := by
  classical
  have ht := ((finite_support x).union (finite_support y)).union
    (Set.finite_iUnion (fun i => finite_support (g i)))
  refine ⟨ht.toFinset,?_,?_,?_⟩
  · exact fun p hp => ht.mem_toFinset.mpr (.inl (.inl hp))
  · exact fun p hp => ht.mem_toFinset.mpr (.inl (.inr hp))
  · exact fun i p hp => ht.mem_toFinset.mpr (.inr (Set.mem_iUnion.mpr ⟨i,hp⟩))

theorem rawNumberField {n : ℕ} {w : Fin (n^2+1) → K} {Y : ℝ}
    (hy : ∀ j, absoluteLogHeight (w j) ≤ Y) : RawBudget w Y := by
  intro d hd b hb
  obtain ⟨s,sd,sb,sw⟩ := cover w d b
  exact ⟨Place K, packet s, v, weight, arch, fun p _ => arch_norm p,
    fun p _ => ultra p, fun p _ => weight_nonneg p, normalized s, formula d hd sd,
    formula _ (by exact_mod_cast hb) sb, fun j => (height _ (sw j)).trans_le (hy j)⟩

#print axioms rawNumberField
end Buchi.S4.Window.NF
