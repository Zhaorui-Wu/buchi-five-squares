import FourTwo

namespace Buchi.S2

private theorem omit_single (f : Fin 5 → Bool) (b : Bool)
    (h : ¬ ∃ i j, i ≠ j ∧ f i = b ∧ f j = b) :
    ∃ p : Fin 5, ∀ i j, i ≠ p → j ≠ p → f i = f j := by
  have hex : ∃ p, ∀ i, i ≠ p → f i ≠ b := by
    by_cases he : ∃ i, f i = b
    · obtain ⟨p,hp⟩ := he
      exact ⟨p,fun i hi hf => h ⟨i,p,hi,hf,hp⟩⟩
    · exact ⟨0,fun i _ hf => he ⟨i,hf⟩⟩
  obtain ⟨p,hp⟩ := hex
  refine ⟨p,fun i j hi hj => ?_⟩
  have he := hp i hi
  have he' := hp j hj
  cases b <;> simp_all

/-- Start with the affine parameter t of the progression itself. If
    there are at most two rational square classes, four entries belong
    to a common class, without imposing an initial distribution. -/
private theorem four_omit_nonzero (t : ℚ) (f : Fin 5 → Bool)
    (hn : ∀ i : Fin 5, t+i.val ≠ 0)
    (hs : ∀ i j, f i = f j → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) :
    ∃ p : Fin 5, ∀ i j : Fin 5, i ≠ p → j ≠ p → ∃ q : ℚ, t+i.val = (t+j.val)*q^2 := by
  by_cases rep : ∀ b : Bool, ∃ i j, i ≠ j ∧ f i = b ∧ f j = b
  · have hd : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
    have he (i : Fin 5) :
        ((t.num + (i.val:ℤ)*t.den : ℤ):ℚ) = (t+i.val)*t.den := by
      push_cast
      rw [(div_eq_iff hd).mp t.num_div_den,add_mul]
    have hclass (i j : Fin 5) (h : f i = f j) : ∃ q : ℚ,
        (t.num:ℚ) + i.val*(t.den:ℤ) = (t.num + (j.val:ℚ)*(t.den:ℤ))*q^2 := by
      obtain ⟨q,hq⟩ := hs i j h
      refine ⟨q, ?_⟩
      push_cast
      rw [(div_eq_iff hd).mp t.num_div_den, ← add_mul, ← add_mul,hq]
      ring
    obtain ⟨b,_,hz⟩ := four_two_classes _ _ t.isCoprime_num_den f
      (rep true) (rep false) hclass
    choose z hz using hz
    have he' (i : Fin 5) : (t+i.val)*t.den = b*(z i:ℚ)^2 := by
      rw [← he,hz,Int.cast_mul,Int.cast_pow]
    refine ⟨0, fun i j _ _ => ?_⟩
    have hn' : (z j:ℚ) ≠ 0 := by
      intro h
      exact mul_ne_zero (hn j) hd ((he' j).trans (by simp [h]))
    refine ⟨(z i:ℚ)/(z j:ℚ),mul_right_cancel₀ hd ?_⟩
    rw [mul_right_comm (t+j.val),he',he']
    field_simp
  · push Not at rep
    obtain ⟨b,hb⟩ := rep
    obtain ⟨p,hp⟩ := omit_single f b (by push Not; exact hb)
    exact ⟨p,fun i j hi hj => hs i j (hp i j hi hj)⟩

/-- A zero entry, if present, occupies a class by itself. -/
theorem four_omit (t : ℚ) (f : Fin 5 → Bool)
    (hs : ∀ i j, f i = f j → ∃ q : ℚ, t+i.val = (t+j.val)*q^2) :
    ∃ p : Fin 5, ∀ i j : Fin 5, i ≠ p → j ≠ p → ∃ q : ℚ, t+i.val = (t+j.val)*q^2 := by
  by_cases hn : ∀ i : Fin 5, t+i.val ≠ 0
  · exact four_omit_nonzero t f hn hs
  push Not at hn
  obtain ⟨p,hp⟩ := hn
  have hf (i : Fin 5) (hi : i ≠ p) : f i ≠ f p := by
    intro h
    obtain ⟨q,hq⟩ := hs i p h
    rw [hp,zero_mul] at hq
    exact hi (Fin.ext (Nat.cast_injective (R := ℚ) (add_left_cancel (hq.trans hp.symm))))
  refine ⟨p, fun i j hi hj => hs i j ?_⟩
  have h1 := hf i hi
  have h2 := hf j hj
  cases hb : f p <;> simp [hb] at h1 h2 <;> simp [h1,h2]

#print axioms four_omit
end Buchi.S2
