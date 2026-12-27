import NoCommonZero

open Polynomial
namespace Buchi.S11

variable {k E : Type} [Field k] [Field E]

/-- Split off each occurrence of a prime through the point. The sum of
the leading coefficient's X degree and the Y degree is additive on nonzero
products and charges at least one for every prime, vertical or not. -/
private theorem through_factors (a : k[X][X] →+* E) (B : k[X][X]) (hb : B ≠ 0) :
    ∃ (G : k[X][X]) (l : List k[X][X]), B = G * l.prod ∧ a G ≠ 0 ∧
      l.length ≤ B.leadingCoeff.natDegree + B.natDegree ∧
      ∀ F ∈ l, Prime F ∧ a F = 0 ∧ F ∣ B := by
  revert hb
  refine UniqueFactorizationMonoid.induction_on_prime B ?_ ?_ ?_
  · exact fun h => (h rfl).elim
  · intro u hu _
    exact ⟨u, [], by simp, (hu.map a).ne_zero, Nat.zero_le _, by simp⟩
  · intro f p hf hp ih _
    obtain ⟨G,l,he,hG,hl,hmem⟩ := ih hf
    have hmem' (F : k[X][X]) (hF : F ∈ l) : Prime F ∧ a F = 0 ∧ F ∣ p*f := by
      obtain ⟨h₁,h₂,h₃⟩ := hmem F hF
      exact ⟨h₁,h₂,h₃.trans (dvd_mul_left _ _)⟩
    have hlen : l.length + 1 ≤ (p*f).leadingCoeff.natDegree + (p*f).natDegree := by
      rw [leadingCoeff_mul, natDegree_mul (leadingCoeff_ne_zero.mpr hp.ne_zero)
        (leadingCoeff_ne_zero.mpr hf), natDegree_mul hp.ne_zero hf]
      have := prime_top_pos hp
      omega
    by_cases hz : a p = 0
    · refine ⟨G,p::l, ?_, hG, hlen, ?_⟩
      · rw [he, List.prod_cons, mul_left_comm]
      · intro F hF
        rcases List.mem_cons.mp hF with rfl | h
        · exact ⟨hp,hz,dvd_mul_right _ _⟩
        · exact hmem' F h
    · refine ⟨p*G,l, ?_, ?_, (Nat.le_succ _).trans hlen, hmem'⟩
      · rw [he, mul_assoc]
      · rw [map_mul]
        exact mul_ne_zero hz hG

/-- Keep repeated factors for the individual projections in §11.2. -/
theorem factor_list (a : k[X][X] →+* E) (B : k[X][X]) (R : ℕ) (hb : B ≠ 0)
    (db : ∀ j ∈ B.support, (B.coeff j).natDegree + j < R) :
    ∃ (G : k[X][X]) (l : List k[X][X]), B = G*l.prod ∧ a G ≠ 0 ∧
      (∀ j ∈ G.support, (G.coeff j).natDegree + j < R) ∧ l.length ≤ R ∧
      ∀ F ∈ l, Prime F ∧ a F = 0 ∧ F ∣ B := by
  obtain ⟨G,l,he,hG,hl,hmem⟩ := through_factors a B hb
  have ht : B.leadingCoeff.natDegree + B.natDegree < R :=
    db B.natDegree (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hb))
  exact ⟨G,l,he,hG,factor_degree_lt hb ⟨l.prod,he⟩ db,hl.trans ht.le,hmem⟩

end Buchi.S11
