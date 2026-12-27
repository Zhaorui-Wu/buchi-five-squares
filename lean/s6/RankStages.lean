import Mathlib

open Module
namespace Buchi.S6
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

def codim (P : Submodule K V) : ℕ := finrank K V - finrank K P

/-- The admissible source just before condition i. -/
def before (P : Submodule K V) (L : Fin n → Submodule K V) (i : Fin n) :=
  P ⊓ ⨅ j < i, L j

theorem mem_before {P : Submodule K V} {L : Fin n → Submodule K V} {i : Fin n} {x : V} :
    x ∈ before P L i ↔ x ∈ P ∧ ∀ j < i, x ∈ L j := by
  simp only [before, Submodule.mem_inf, Submodule.mem_iInf]

/-- The actual cost of imposing Q on the remaining source P. -/
def stepCost (P Q : Submodule K V) : ℕ := finrank K P - finrank K (P ⊓ Q : Submodule K V)

variable [FiniteDimensional K V]

theorem cost_add_inter (P Q : Submodule K V) :
    stepCost P Q + finrank K (P ⊓ Q : Submodule K V) = finrank K P :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

theorem cost_add_overlap (P Q : Submodule K V) :
    stepCost P Q + codim (P ⊔ Q) = codim Q := by
  have h := P.finrank_sup_add_finrank_inf_eq Q
  have h₁ := cost_add_inter P Q
  have h₂ := Submodule.finrank_le (P ⊔ Q : Submodule K V)
  unfold codim
  omega

private def prefixSpace (P : Submodule K V) (L : Fin n → Submodule K V) (t : Fin (n+1)) :=
  P ⊓ ⨅ j : Fin n, ⨅ _ : j.val < t.val, L j

omit [FiniteDimensional K V] in
private theorem prefix_next (P : Submodule K V) (L : Fin n → Submodule K V) (i : Fin n) :
    prefixSpace P L i.succ = before P L i ⊓ L i := by
  ext x
  simp only [prefixSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_before, Fin.val_succ]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨⟨hp,fun j hj => h j (Nat.lt_succ_of_lt hj)⟩, h i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hp,h⟩,hi⟩
    refine ⟨hp, fun j hj => ?_⟩
    rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
    · exact hi
    · exact h j hlt

/-- Telescoping the actual rank losses works from an arbitrary starting
space P, in particular from the common low-degree kernel in the second pass. -/
theorem stage_cost (P : Submodule K V) (L : Fin n → Submodule K V) :
    (∑ i, stepCost (before P L i) (L i)) +
      finrank K (P ⊓ ⨅ i, L i : Submodule K V) = finrank K P := by
  let F (t : Fin (n+1)) := finrank K (prefixSpace P L t)
  have h := (Fin.sum_univ_castSucc F).symm.trans (Fin.sum_univ_succ F)
  have h₀ : F 0 = finrank K P := by
    have he : prefixSpace P L 0 = P := by
      ext x
      simp [prefixSpace]
    exact congrArg (fun Q : Submodule K V => finrank K Q) he
  have hn : F (Fin.last n) = finrank K (P ⊓ ⨅ i, L i : Submodule K V) := by
    have he : prefixSpace P L (Fin.last n) = P ⊓ ⨅ i, L i := by
      ext x
      simp only [prefixSpace, Submodule.mem_inf, Submodule.mem_iInf, Fin.val_last]
      exact and_congr_right fun _ => ⟨fun hx j => hx j j.isLt, fun hx j _ => hx j⟩
    exact congrArg (fun Q : Submodule K V => finrank K Q) he
  have hstep (i : Fin n) : stepCost (before P L i) (L i) + F i.succ = F i.castSucc := by
    unfold F
    rw [prefix_next]
    exact cost_add_inter _ _
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hstep i)
  rw [Finset.sum_add_distrib] at ht
  rw [← ht, h₀, hn] at h
  omega

/-- Equation (6.1) on the primal side. The annihilator of a sum of
kernels is precisely the intersection of their dual row spaces. -/
theorem stage_formula (P : Submodule K V) (L : Fin n → Submodule K V) :
    (∑ i, codim (L i)) + codim P = codim (P ⊓ ⨅ i, L i) +
      ∑ i, codim (before P L i ⊔ L i) := by
  have h := stage_cost P L
  have hP := Submodule.finrank_le P
  have he (i : Fin n) := (cost_add_overlap (before P L i) (L i)).symm
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  unfold codim
  omega

/-- Combined count for (6.3), in a form avoiding truncated subtraction.
Both stages may have arbitrary lengths. -/
theorem rank_lower {m : ℕ} (L : Fin n → Submodule K V) (Q : Fin m → Submodule K V)
    (low saved : Fin n → ℕ) (cost : Fin m → ℕ)
    (hl : ∀ i, codim (L i) ≤ low i)
    (hs : ∀ i, saved i ≤ codim (before ⊤ L i ⊔ L i))
    (hc : ∀ i, stepCost (before (⨅ j, L j) Q i) (Q i) ≤ cost i) :
    finrank K V + (∑ i, saved i) ≤
      finrank K ((⨅ i, L i) ⊓ (⨅ i, Q i) : Submodule K V) +
      (∑ i, low i) + (∑ i, cost i) := by
  have h := stage_formula ⊤ L
  rw [inf_of_le_right le_top, show codim (⊤ : Submodule K V) = 0 by simp [codim], add_zero] at h
  have ht := stage_cost (⨅ j, L j) Q
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  have hb := Submodule.finrank_le (⨅ j, L j : Submodule K V)
  unfold codim at *
  omega

/-- Reserve an arbitrary final kernel, e.g. inequalities on S-energy. -/
theorem rank_witness_extra {m : ℕ} (L : Fin n → Submodule K V) (Q : Fin m → Submodule K V)
    (low saved : Fin n → ℕ) (cost : Fin m → ℕ)
    (hl : ∀ i, codim (L i) ≤ low i)
    (hs : ∀ i, saved i ≤ codim (before ⊤ L i ⊔ L i))
    (hc : ∀ i, stepCost (before (⨅ j, L j) Q i) (Q i) ≤ cost i)
    (Z : Submodule K V) (extra : ℕ) (hz : codim Z ≤ extra)
    (hgap : (∑ i, low i) + (∑ i, cost i) + extra < finrank K V + ∑ i, saved i) :
    ∃ x : V, x ≠ 0 ∧ (∀ i, x ∈ L i) ∧ (∀ i, x ∈ Q i) ∧ x ∈ Z := by
  let P := (⨅ i, L i) ⊓ (⨅ i, Q i)
  have h : extra < finrank K P := by
    have hr := rank_lower L Q low saved cost hl hs hc
    unfold P
    omega
  have hne : P ⊓ Z ≠ ⊥ := by
    intro h0
    have ht := cost_add_overlap P Z
    have he := cost_add_inter P Z
    rw [h0, finrank_bot] at he
    omega
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x,hx0,(Submodule.mem_iInf _).mp hx.1.1,(Submodule.mem_iInf _).mp hx.1.2,hx.2⟩

theorem rank_witness {m : ℕ} (L : Fin n → Submodule K V) (Q : Fin m → Submodule K V)
    (low saved : Fin n → ℕ) (cost : Fin m → ℕ)
    (hl : ∀ i, codim (L i) ≤ low i)
    (hs : ∀ i, saved i ≤ codim (before ⊤ L i ⊔ L i))
    (hc : ∀ i, stepCost (before (⨅ j, L j) Q i) (Q i) ≤ cost i)
    (hgap : (∑ i, low i) + (∑ i, cost i) < finrank K V + ∑ i, saved i) :
    ∃ x : V, x ≠ 0 ∧ (∀ i, x ∈ L i) ∧ ∀ i, x ∈ Q i := by
  obtain ⟨x,hx,hlx,hqx,_⟩ := rank_witness_extra L Q low saved cost hl hs hc ⊤ 0
    (by simp [codim]) (by simpa only [add_zero] using hgap)
  exact ⟨x,hx,hlx,hqx⟩

end
end Buchi.S6
