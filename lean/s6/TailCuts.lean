import TailTypes

namespace Buchi.S6.Tail
noncomputable section

/-- A divider follows each of the 42 coordinates. Number its position
from zero, so it is displaced by one for each preceding divider. -/
private def partialSum (v : Vec) (r : ℕ) : ℕ :=
  ∑ i : Fin 42 with i.val < r, v i

private theorem partial_mono (v : Vec) : Monotone (partialSum v) := by
  intro a b h
  apply Finset.sum_le_sum_of_subset
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le h⟩

private theorem partial_step (v : Vec) (r : ℕ) (hr : r < 42) :
    partialSum v (r+1) = partialSum v r + v ⟨r,hr⟩ := by
  have he : (Finset.univ.filter fun i : Fin 42 => i.val < r+1) =
      insert ⟨r,hr⟩ (Finset.univ.filter fun i => i.val < r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [partialSum, he, Finset.sum_insert (by simp), add_comm]
  rfl

private theorem partial_full (v : Vec) : partialSum v 42 = ∑ i, v i := by
  unfold partialSum
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]

private def pos (v : Vec) (i : Fin 42) := partialSum v (i.val+1) + i.val

private theorem pos_strict (v : Vec) : StrictMono (pos v) := by
  intro i j hij
  have h : i.val < j.val := hij
  exact Nat.add_lt_add_of_le_of_lt (partial_mono v (by omega)) h

private def dividers (v : Vec) := Finset.univ.image (pos v)

private theorem dividers_card (v : Vec) : (dividers v).card = 42 := by
  rw [dividers, Finset.card_image_of_injective _ (pos_strict v).injective,
    Finset.card_univ, Fintype.card_fin]

private theorem dividers_mem {n : ℕ} {v : Vec} (hv : v ∈ dots n) :
    dividers v ∈ cuts (n+42) := by
  refine Finset.mem_powersetCard.mpr ⟨?_, dividers_card v⟩
  intro m hm
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  have hp : partialSum v (i.val+1) ≤ n :=
    (partial_mono v i.isLt).trans (by rw [partial_full]; exact mem_dots.mp hv)
  exact Finset.mem_range.mpr (Nat.add_lt_add_of_le_of_lt hp i.isLt)

/-- Position immediately after the previous divider, with origin 0. -/
private def start (f : Fin 42 → ℕ) (r : ℕ) : ℕ :=
  if h : 0 < r ∧ r ≤ 42 then f ⟨r-1, by omega⟩ + 1 else 0

private def gaps (f : Fin 42 → ℕ) : Vec := fun i => f i - start f i.val

private theorem start_next (f : Fin 42 → ℕ) (r : ℕ) (hr : r < 42) :
    start f (r+1) = f ⟨r,hr⟩ + 1 := by
  rw [start, dite_eq_left (by omega)]
  exact congrArg (fun i => f i + 1) (Fin.ext (Nat.add_sub_cancel r 1))

private theorem start_le (f : Fin 42 → ℕ) (hf : StrictMono f) (i : Fin 42) :
    start f i.val ≤ f i := by
  unfold start
  split
  · next h => exact hf (show (⟨i.val-1, by omega⟩ : Fin 42) < i from
      (show i.val-1 < i.val by omega))
  · exact Nat.zero_le _

private theorem partial_gaps (f : Fin 42 → ℕ) (hf : StrictMono f) (r : ℕ) (hr : r ≤ 42) :
    partialSum (gaps f) r + r = start f r := by
  induction r with
  | zero => simp [partialSum, start]
  | succ r ih =>
    have h : r < 42 := by omega
    have hl := start_le f hf ⟨r,h⟩
    have hi := ih h.le
    rw [partial_step _ _ h, start_next _ _ h]
    dsimp only [gaps] at hl ⊢
    omega

private theorem pos_gaps (f : Fin 42 → ℕ) (hf : StrictMono f) : pos (gaps f) = f := by
  funext i
  have h := partial_gaps f hf (i.val+1) i.isLt
  rw [start_next _ _ i.isLt] at h
  change partialSum (gaps f) (i.val+1) + (i.val+1) = f i + 1 at h
  unfold pos
  omega

private theorem gaps_pos (v : Vec) : gaps (pos v) = v := by
  have he (r : ℕ) (hr : r ≤ 42) : start (pos v) r = partialSum v r + r := by
    cases r with
    | zero => simp [start, partialSum]
    | succ r =>
      rw [start_next _ _ hr]
      unfold pos
      simp [add_assoc]
  funext i
  rw [gaps, he _ i.isLt.le, pos, partial_step _ _ i.isLt]
  change partialSum v i.val + v i + i.val - (partialSum v i.val + i.val) = v i
  omega

private theorem dividers_inj : Function.Injective dividers := by
  intro u v huv
  have hu : pos u = (dividers u).orderEmbOfFin (dividers_card u) :=
    Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (pos_strict u)
  have hv : pos v = (dividers u).orderEmbOfFin (dividers_card u) :=
    Finset.orderEmbOfFin_unique (dividers_card u) (fun i => by
      rw [huv]
      exact Finset.mem_image_of_mem (pos v) (Finset.mem_univ i)) (pos_strict v)
  exact (gaps_pos u).symm.trans ((congrArg gaps (hu.trans hv.symm)).trans (gaps_pos v))

theorem dots_lower (n : ℕ) : (n+42).choose 42 ≤ (dots n).card := by
  have hc : (cuts (n+42)).card = (n+42).choose 42 := by
    rw [cuts, Finset.card_powersetCard, Finset.card_range]
  rw [← hc]
  refine Finset.card_le_card_of_surjOn dividers ?_
  intro s hs
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
  let f : Fin 42 ↪o ℕ := s.orderEmbOfFin hcard
  refine ⟨gaps f, mem_dots.mpr ?_, ?_⟩
  · have h := partial_gaps f f.strictMono 42 le_rfl
    rw [partial_full, start_next _ 41 (by decide)] at h
    have ht : f ⟨41, by decide⟩ < n+42 :=
      Finset.mem_range.mp (hsub (s.orderEmbOfFin_mem hcard _))
    omega
  · rw [dividers, pos_gaps f f.strictMono]
    exact s.image_orderEmbOfFin_univ hcard

theorem dots_card (n : ℕ) : (dots n).card = (n+42).choose 42 := by
  apply Nat.le_antisymm _ (dots_lower n)
  have hc : (cuts (n+42)).card = (n+42).choose 42 := by
    rw [cuts, Finset.card_powersetCard, Finset.card_range]
  rw [← hc]
  exact Finset.card_le_card_of_injOn dividers (fun _ h => dividers_mem h) dividers_inj.injOn

theorem heavy_upper (n l : ℕ) : (heavy n l).card ≤ (rare (n+42) l).card := by
  refine Finset.card_le_card_of_injOn dividers ?_ dividers_inj.injOn
  intro v hv
  obtain ⟨hd,hf⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨dividers_mem hd, ?_⟩
  let small := Finset.univ.image (fun i : Fin 20 => pos v ⟨i.val,by omega⟩)
  have hs : dividers v ∩ Finset.range l ⊆ small := by
    intro m hm
    obtain ⟨h,hlt⟩ := Finset.mem_inter.mp hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have hi : i.val < 20 := by
      by_contra! hi
      have hfront : l < partialSum v 21 := hf
      have hle : partialSum v 21 ≤ partialSum v (i.val+1) := partial_mono v (by omega)
      exact (not_lt_of_ge (hfront.le.trans (hle.trans (Nat.le_add_right _ _))))
        (Finset.mem_range.mp hlt)
    exact Finset.mem_image.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩
  refine (Finset.card_le_card hs).trans ?_
  exact Finset.card_image_le.trans (by simp)

end
end Buchi.S6.Tail
