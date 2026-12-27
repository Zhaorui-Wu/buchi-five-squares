import FourBoundary

namespace Buchi.S2

private theorem zero_triple (p : Fin 5) :
    ∃ i j k : Fin 5, j ≠ p ∧ k ≠ p ∧
      ¬ IsSquare (((i.val:ℚ)-p.val)/(j.val-p.val:ℚ)) ∧
      ¬ IsSquare (((i.val:ℚ)-p.val)/(k.val-p.val:ℚ)) ∧
      ¬ IsSquare (((j.val:ℚ)-p.val)/(k.val-p.val:ℚ)) := by
  fin_cases p
  · exact ⟨1,2,3,by decide +kernel⟩
  · exact ⟨0,2,3,by decide +kernel⟩
  · exact ⟨1,3,4,by decide +kernel⟩
  · exact ⟨4,2,1,by decide +kernel⟩
  · exact ⟨3,2,1,by decide +kernel⟩

/-- If a term vanished then three of the four remaining distances to
    its index would be in distinct rational square classes. -/
theorem four_trace_nonzero (t : ℚ) (f : Fin 5 → Bool)
    (hs : ∀ i j, f i = f j → t+j.val ≠ 0 → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) :
    ∀ i : Fin 5, t+i.val ≠ 0 := by
  intro p hp
  obtain ⟨i,j,k,hj,hk,hij,hik,hjk⟩ := zero_triple p
  have same (a b : Fin 5) (hb : b ≠ p) (h : f a = f b) :
      IsSquare (((a.val:ℚ)-p.val)/(b.val-p.val:ℚ)) := by
    have hn : t+b.val ≠ 0 := fun he =>
      hb (Fin.ext (Nat.cast_injective (R := ℚ) (add_left_cancel (he.trans hp.symm))))
    obtain ⟨q,hq⟩ := hs a b h hn
    rw [show (a.val:ℚ)-p.val = t+a.val by linarith,
      show (b.val:ℚ)-p.val = t+b.val by linarith]
    exact ⟨q, (div_eq_iff hn).mpr (by rw [hq,pow_two,mul_comm])⟩
  have h : f i = f j ∨ f i = f k ∨ f j = f k := by
    cases f i <;> cases f j <;> cases f k <;> simp
  exact h.elim (fun e => hij (same i j hj e)) fun h =>
    h.elim (fun e => hik (same i k hk e)) (fun e => hjk (same j k hk e))

#print axioms four_trace_nonzero

variable {L : Type} [Field L] [CharZero L]

/-- Two different reversals cannot both act nontrivially on the
    normalized parameter. -/
theorem four_trace_parameter (τ : L →+* L)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z) (T : L)
    (h₃ : τ T = T ∨ τ T = -3-T) (h₅ : τ T = T ∨ τ T = -5-T) :
    ∃ t : ℚ, (t:L) = T := by
  apply fix
  rcases h₃ with h|h
  · exact h
  rcases h₅ with h'|h'
  · exact h'
  exact False.elim ((by norm_num : (-3:L) ≠ -5) (sub_left_inj.mp (h.symm.trans h')))

/-- For a rational normalized parameter and an arbitrary common scale,
    the conjugation ratios take at most two values. Equal ratios give
    rational quotients of roots, even without a chosen radical. -/
theorem four_trace_classes (τ : L →+* L)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (t : ℚ) (B : L) (hB : B ≠ 0) (y : Fin 5 → L)
    (hy : ∀ i, y i ^ 2 = B*((t:L)+i.val)) :
    ∃ f : Fin 5 → Bool, ∀ i j, f i = f j → ∃ q : ℚ, t+i.val = (t+j.val)*q^2 := by
  classical
  let v (i : Fin 5) := τ (y i) / y i
  have hcast (i : Fin 5) (h : t+i.val ≠ 0) : (t:L)+i.val ≠ 0 := by exact_mod_cast h
  have hn (i : Fin 5) (h : t+i.val ≠ 0) : y i ≠ 0 := by
    intro he
    exact mul_ne_zero hB (hcast i h) ((hy i).symm.trans (by simp [he]))
  have hv (i : Fin 5) (h : t+i.val ≠ 0) : v i ^ 2 = τ B / B := by
    unfold v
    rw [div_pow, ← map_pow, hy, map_mul, map_add, map_ratCast, map_natCast]
    exact mul_div_mul_right _ _ (hcast i h)
  obtain ⟨p,hp⟩ : ∃ p : Fin 5, t+p.val ≠ 0 := by
    by_cases h : t = 0
    · exact ⟨1,by norm_num [h]⟩
    · exact ⟨0,by simpa⟩
  let f (i : Fin 5) := decide (v i = v p)
  have hs (i j : Fin 5) (h : f i = f j) (hj : t+j.val ≠ 0) :
      ∃ q : ℚ, t+i.val = (t+j.val)*q^2 := by
    by_cases hi : t+i.val = 0
    · exact ⟨0,by simp [hi]⟩
    have he : v i = v j := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hv i hi).trans (hv p hp).symm) with ei|ei
      · have hj' : v j = v p := by simpa [f,ei] using h.symm
        exact ei.trans hj'.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hv j hj).trans (hv p hp).symm) with ej|ej
      · simpa [f,ej] using h
      · exact ei.trans ej.symm
    have hfix : τ (y i/y j) = y i/y j := by
      rw [map_div₀,div_eq_div_iff ((map_ne_zero τ).mpr (hn j hj)) (hn j hj)]
      rw [mul_comm (y i)]
      exact (div_eq_div_iff (hn i hi) (hn j hj)).mp he
    obtain ⟨q,hq⟩ := fix _ hfix
    refine ⟨q, Rat.cast_injective (α := L) ?_⟩
    push_cast
    rw [hq,div_pow,hy,hy,mul_div_mul_left _ _ hB,mul_div_cancel₀ _ (hcast j hj)]
  have hn' := four_trace_nonzero t f hs
  exact ⟨f, fun i j h => hs i j h (hn' j)⟩

#print axioms four_trace_classes

/-- The arithmetic consequence of the two trace alternatives for the
    consecutive quartets. No choice of exceptional indices, squarefree
    parts, normalizing field element or initial integral scale is needed. -/
theorem four_trace_gap (τ : L →+* L)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (A B : L) (hB : B ≠ 0) (y : Fin 5 → L)
    (hy : ∀ i, y i ^ 2 = A + i.val*B)
    (h₃ : τ (A/B) = A/B ∨ τ (A/B) = -3-A/B)
    (h₅ : τ (A/B) = A/B ∨ τ (A/B) = -5-A/B) :
    ∃ t : ℚ, (t:L) = A/B ∧ (∀ i, y i ≠ 0) ∧ ∃ p : Fin 5,
      (∀ i j, i ≠ p → j ≠ p → ∃ q : ℚ, y i = q*y j) ∧
      Real.log 3 ≤ boundaryHeight p t := by
  obtain ⟨t,ht⟩ := four_trace_parameter τ fix (A/B) h₃ h₅
  have hy' (i : Fin 5) : y i ^ 2 = B*((t:L)+i.val) := by
    rw [hy,ht,mul_add,mul_div_cancel₀ _ hB,mul_comm B]
  obtain ⟨f,hf⟩ := four_trace_classes τ fix t B hB y hy'
  obtain ⟨p,hp⟩ := four_omit t f hf
  refine ⟨t,ht,?_,p,?_,four_omission_gap t p hp⟩
  · have hn := four_trace_nonzero t f (fun i j h _ => hf i j h)
    intro i hi
    have hti : (t:L)+i.val ≠ 0 := by exact_mod_cast hn i
    exact mul_ne_zero hB hti ((hy' i).symm.trans (by simp [hi]))
  · intro i j hi hj
    obtain ⟨q,hq⟩ := hp i j hi hj
    have hr : (t:L)+i.val = (t+j.val)*(q:L)^2 := by exact_mod_cast hq
    have he : (y i)^2 = ((q:L)*y j)^2 := by rw [mul_pow,hy',hy',hr]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨q,he⟩
    · exact ⟨-q,by rw [Rat.cast_neg,neg_mul]; exact he⟩

#print axioms four_trace_gap
end Buchi.S2
