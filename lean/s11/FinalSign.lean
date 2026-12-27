import LastSign
import WitnessFamily
import MomentCost

open Polynomial Buchi.S9
namespace Buchi.S11
noncomputable section
variable {S L : Type} [CommRing S] [Field L]

def last (σ : S →+* S[X]) (s : Set S) (X Y : S) (K k P : ℕ) (w : S → ℝ) : Set S :=
  {z | z ∈ scaledSpan σ (insert ((X*Y)^K) s) (k*P) ∧
    (σ z).natDegree ≤ k*P ∧ w z ≤ K*(w X+w Y)-1}

theorem CostBound.neg_le {F : Type} [Field F] [Algebra F S] {w : S → ℝ}
    (hw : CostBound F w) (x : S) : w (-x) ≤ w x := by
  have h : w (-1) ≤ 0 := by simpa using hw.scalar_le (-1)
  simpa using (hw.mul_le (-1) x).trans (add_le_add h (le_refl (w x)))

private theorem signed_cost (U X Y Z : S) (K j d : ℕ) (w : S → ℝ) (δ : ℝ)
    (hjd : j*d ≤ K) (hwm : ∀ x y, w (x*y) ≤ w x + w y)
    (hwn : ∀ x, w (-x) ≤ w x) (hw1 : w 1 ≤ 0)
    (hz : w Z ≤ d*w X - δ) (hu : w U + 1 ≤ j*δ) :
    w (U*(X^(K-j*d)*Y^K*(-Z)^j)) ≤ K*(w X+w Y)-1 := by
  have hp (x : S) (n : ℕ) (a : ℝ) (ha : w x ≤ a) : w (x^n) ≤ n*a := by
    induction n with
    | zero => simpa using hw1
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (hwm _ _).trans (add_le_add ih ha)
  have hxy := (hwm _ _).trans (add_le_add (hp X (K-j*d) _ le_rfl) (hp Y K _ le_rfl))
  have hxyz := (hwm _ _).trans (add_le_add hxy (hp (-Z) j _ ((hwn Z).trans hz)))
  refine (hwm _ _).trans ((add_le_add (le_refl (w U)) hxyz).trans ?_)
  rw [Nat.cast_sub hjd, Nat.cast_mul]
  linarith only [hu]

/-- The difference representation pays the signed divisor; the factored
remainder controls the total degree and cost of the very same witness. -/
theorem final_sign (σ : S →+* S[X]) (b : S →+* L) (s : Set S) (U X Y B Z : S)
    (K j d P k d₀ t : ℕ) (w : S → ℝ) (δ : ℝ)
    (hjd : j*d ≤ K) (ht : t < K) (hk : d₀+4*K < k) (hB : B = X^d+Z)
    (bu : b U ≠ 0) (bx : b X ≠ 0) (by' : b Y ≠ 0) (hb : b (U*B) = 0)
    (hs : U*B ∈ scaledSpan σ s (d₀*P))
    (du : (σ U).natDegree ≤ t*P) (dx : (σ X).natDegree ≤ P)
    (dy : (σ Y).natDegree ≤ P) (dz : (σ Z).natDegree ≤ d*P)
    (hwm : ∀ x y, w (x*y) ≤ w x + w y) (hwn : ∀ x, w (-x) ≤ w x)
    (hw1 : w 1 ≤ 0) (hwz : Z = 0 ∨ w Z ≤ d*w X - δ)
    (hwu : w U + 1 ≤ j*δ) (hj : 0 < j) :
    ∃ z ∈ last σ s X Y K k P w, b z ≠ 0 := by
  obtain ⟨Q, he, dq, dr⟩ := last_sign σ (X^d) Z B X Y d j K P rfl hB hjd dx dy dz
  have heq : U*(X^(K-j*d)*Y^K*(-Z)^j) = U*(X*Y)^K + (-Q)*(U*B) := by
    rw [neg_mul, mul_left_comm Q, he]
    ring
  have bn : b (U*(X^(K-j*d)*Y^K*(-Z)^j)) ≠ 0 := by
    rw [heq, map_add, map_mul b (-Q), hb, mul_zero, add_zero, map_mul, map_pow, map_mul]
    exact mul_ne_zero bu (pow_ne_zero _ (mul_ne_zero bx by'))
  refine ⟨_, ⟨?_, ?_, ?_⟩, bn⟩
  · rw [heq]
    apply add_mem
    · exact AddSubmonoid.subset_closure ⟨_, Set.mem_insert _ _, U, rfl,
        du.trans (Nat.mul_le_mul_right P (by omega))⟩
    · have dn : (σ (-Q)).natDegree ≤ 3*K*P := by simpa using dq
      apply scaled_mono _ (scaled_mul dn (scaled_subset (Set.subset_insert _ _) hs))
      rw [← add_mul]
      exact Nat.mul_le_mul_right P (by omega)
  · rw [map_mul]
    refine (natDegree_mul_le_of_le du dr).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right P (by omega)
  · rcases hwz with hz | hz
    · simp [hz, zero_pow hj.ne'] at bn
    · exact signed_cost U X Y Z K j d w δ hjd hwm hwn hw1 hz hwu

#print axioms CostBound.neg_le
#print axioms final_sign
end
end Buchi.S11
