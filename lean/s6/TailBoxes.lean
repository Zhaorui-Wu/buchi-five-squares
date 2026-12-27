import TailTypes

namespace Buchi.S6.Tail
noncomputable section

private def cells (w : Vec) : Finset Vec :=
  Fintype.piFinset fun i => Finset.range (w i)

private def unpack (w v : Vec) : Vec × Vec :=
  (fun i => v i / w i, fun i => v i % w i)

private def pack (w : Vec) (v : Vec × Vec) : Vec :=
  fun i => v.1 i * w i + v.2 i

private theorem pack_unpack (w : Vec) : Function.LeftInverse (pack w) (unpack w) := by
  intro v
  funext i
  exact Nat.div_add_mod' (v i) (w i)

private theorem unpack_pack (w : Vec) (hw : ∀ i, 0 < w i) (v : Vec × Vec)
    (hv : v.2 ∈ cells w) : unpack w (pack w v) = v := by
  have hr (i) : v.2 i < w i := Finset.mem_range.mp (Fintype.mem_piFinset.mp hv i)
  apply Prod.ext
  · funext i
    change (v.1 i * w i + v.2 i) / w i = v.1 i
    rw [Nat.mul_comm, Nat.mul_add_div (hw i), Nat.div_eq_of_lt (hr i), Nat.add_zero]
  · funext i
    exact Nat.mul_add_mod_of_lt (hr i)

private theorem components (s t : Finset Vec) (v : Vec × Vec)
    (h : v ∈ (↑(s ×ˢ t) : Set (Vec × Vec))) : v.1 ∈ s ∧ v.2 ∈ t :=
  Finset.mem_product.mp (show v ∈ s ×ˢ t from h)

private theorem members_product (s t r : Finset Vec) (f : Vec × Vec → Vec)
    (g : Vec → Vec × Vec)
    (hf : ∀ v : Vec × Vec, v.1 ∈ s → v.2 ∈ t → f v ∈ r)
    (hg : ∀ v : Vec × Vec, v.2 ∈ t → g (f v) = v) : (s ×ˢ t).card ≤ r.card := by
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro v hv
    have h := components s t v hv
    exact hf v h.1 h.2
  · intro u hu v hv h
    have he := congrArg g h
    rwa [hg u (components s t u hu).2, hg v (components s t v hv).2] at he

private theorem mem_heavy {v : Vec} {n l : ℕ} (hn : ∑ i, v i ≤ n)
    (hl : l < ∑ i ∈ front, v i) : v ∈ heavy n l :=
  Finset.mem_filter.mpr ⟨mem_dots.mpr hn,hl⟩

private theorem cells_lt (w v : Vec) (h : v ∈ cells w) (i : Fin 42) : v i < w i :=
  Finset.mem_range.mp (Fintype.mem_piFinset.mp h i)

private theorem cancel_cells {c d a b h : ℕ} (hc : 0 < c) (lower : d ≤ a * c)
    (upper : b * c ≤ h) : d * b ≤ h * a := by
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ = d * (b * c) := Nat.mul_assoc _ _ _
    _ ≤ (a * c) * h := Nat.mul_le_mul lower upper
    _ = _ := by ac_rfl

/-- Compare the weighted tail with ordinary lattice points by refining
each box into its unit cells. Both injections use the same set of residues,
so its positive cardinality cancels without a volume approximation. -/
theorem boxes (w : Vec) (hw : ∀ i, 0 < w i) (n l : ℕ) (a b : Finset Vec)
    (ha : ∀ v : Vec, (∑ i, v i * w i) ≤ n → v ∈ a)
    (hb : ∀ v ∈ b, (∑ i, v i * w i) ≤ n ∧ l < ∑ i ∈ front, v i * w i) :
    (dots n).card * b.card ≤ (heavy (n + ∑ i, w i) l).card * a.card := by
  have hp : 0 < (cells w).card := Finset.card_pos.mpr
    ⟨0, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hw i)⟩
  have lower : (dots n).card ≤ (a ×ˢ cells w).card := by
    refine Finset.card_le_card_of_injOn (unpack w) ?_ (pack_unpack w).injective.injOn
    intro v hv
    refine Finset.mem_product.mpr ⟨ha _ ?_, Fintype.mem_piFinset.mpr
      fun i => Finset.mem_range.mpr (Nat.mod_lt (v i) (hw i))⟩
    exact (Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (v i) (w i)).trans
      (mem_dots.mp hv)
  have upper : (b ×ˢ cells w).card ≤ (heavy (n + ∑ i, w i) l).card := by
    refine members_product b (cells w) _ (pack w) (unpack w) ?_ (unpack_pack w hw)
    intro v hv hc
    have ht := hb v.1 hv
    refine mem_heavy (v := pack w v) ?_ ?_
    · unfold pack
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add ht.1 (Finset.sum_le_sum fun i _ => (cells_lt w v.2 hc i).le)
    · exact ht.2.trans_le (Finset.sum_le_sum fun i _ => Nat.le_add_right _ (v.2 i))
  rw [Finset.card_product] at lower upper
  exact cancel_cells hp lower upper

#print axioms boxes
end
end Buchi.S6.Tail
