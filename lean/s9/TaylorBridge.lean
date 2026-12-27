import Thicken

open Polynomial
namespace Buchi.S9

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Translate the base variable y by t, with t the outer indeterminate. -/
noncomputable def yShift (f : R[X]) : R[X][X] := taylor (X : R[X]) (f.map C)

theorem yShift_coeff (f : R[X]) (n : ℕ) :
    (yShift f).coeff n = hasseDeriv n f := by
  rw [yShift, taylor_coeff, hasseDeriv_map, ← eval₂_eq_eval_map, eval₂_C_X]

/-- The top translated coefficient is already a polynomial in y^P and
    nonzero modulo F in the original ring, before adjoining W. -/
theorem top_y [IsDomain R] (p a : ℕ) [Fact p.Prime] [CharP R p]
    (F Q : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0) (hq : ¬ F ∣ Q) :
    ∃ G : R[X], ¬ F ∣ expand R (p^a) G ∧
      (yShift F ^ (p^a-1) * yShift Q).coeff (p^a-1) = expand R (p^a) G := by
  have h0 : (yShift Q).coeff 0 = Q := by rw [yShift_coeff, hasseDeriv_zero']
  have ht : X ∣ yShift F - C F := by
    rw [X_dvd_iff, coeff_sub, yShift_coeff, hasseDeriv_zero', coeff_C_zero, sub_self]
  obtain ⟨A,hA⟩ := ht
  have he := sub_eq_iff_eq_add'.mp hA
  have h1 : A.coeff 0 = F.derivative := by
    have hx := yShift_coeff F 1
    rw [he, coeff_add, coeff_C, ite_eq_right (by decide), zero_add, coeff_X_mul,
      hasseDeriv_one'] at hx
    exact hx
  obtain ⟨G,hG⟩ := residue p a (F ^ (p^a-1) * Q)
  rw [← yShift_coeff, yShift, Polynomial.map_mul, Polynomial.map_pow,
    taylor_mul, taylor_pow] at hG
  change (yShift F ^ (p^a-1) * yShift Q).coeff (p^a-1) = expand R (p^a) G at hG
  refine ⟨G, ?_, hG⟩
  rw [← hG]
  have h := thicken p a F hf A (yShift Q) (yShift Q) 0
    (by rwa [h0]) (by rwa [h1, dvd_derivative_iff]) (by simp)
  simpa only [← he] using h.1

/-- (9.2) → (9.3) at v = y^P. The translated L and V may live in a
    larger coefficient ring S (including W); G is over R (without W).
    No injectivity or flatness assumption on the comparison map is needed. -/
theorem thicken_y_map [IsDomain R] (p a : ℕ) [Fact p.Prime] [CharP R p] [CharP S p]
    (F Q : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0) (hq : ¬ F ∣ Q)
    (ι : R[X] →+* S) (L V : S[X])
    (h : (yShift Q).map ι = L + (yShift F).map ι * V) :
    ∃ G : R[X], ¬ F ∣ expand R (p^a) G ∧
      hasseDeriv (p^a-1) (F ^ (p^a-1) * Q) = expand R (p^a) G ∧
      ι (expand R (p^a) G) =
        ((yShift F).map ι ^ (p^a-1) * L).coeff (p^a-1) + ι F ^ (p^a) * V.coeff (p^a-1) := by
  have hp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨G,hn,hG⟩ := top_y p a F Q hf hy hq
  refine ⟨G, hn, ?_, ?_⟩
  · rw [← yShift_coeff, yShift, Polynomial.map_mul, Polynomial.map_pow, taylor_mul, taylor_pow]
    exact hG
  have ht : X ∣ (yShift F).map ι - C (ι F) := by
    rw [X_dvd_iff, coeff_sub, coeff_map, yShift_coeff, hasseDeriv_zero', coeff_C_zero, sub_self]
  obtain ⟨A,hA⟩ := ht
  rw [← hG, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, h, mul_add,
    coeff_add, ← mul_assoc _ ((yShift F).map ι), ← pow_succ, Nat.sub_add_cancel hp,
    sub_eq_iff_eq_add'.mp hA, frob_coeff p a _ _ _ _ (by omega)]

theorem thicken_y [IsDomain R] (p a : ℕ) [Fact p.Prime] [CharP R p]
    (F Q : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0) (hq : ¬ F ∣ Q)
    (L V : R[X][X]) (h : yShift Q = L + yShift F * V) :
    ∃ G : R[X], ¬ F ∣ expand R (p^a) G ∧
      expand R (p^a) G =
        (yShift F ^ (p^a-1) * L).coeff (p^a-1) + F ^ (p^a) * V.coeff (p^a-1) := by
  obtain ⟨G, hn, _, hG⟩ := thicken_y_map p a F Q hf hy hq (RingHom.id _) L V (by simpa)
  exact ⟨G, hn, by simpa using hG⟩

#print axioms thicken_y_map
#print axioms thicken_y
end Buchi.S9
