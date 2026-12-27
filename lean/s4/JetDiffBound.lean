import JetDiffLocal
import JetDiffDegree

/- A common envelope controls the numerator and denominator of every
   Taylor derivative of order at most 6 B³. The two convolution factors
   in a bivariate product cost two powers of the envelope. -/
open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
variable {K : Type} [Field K] [NumberField K]
    {F G : K[X][X]} {p : Place K} {A : ℝ} {d r s k : ℕ}

theorem LocalBound.flow (hf : LocalBound p A F r) (hg : LocalBound p A G s)
    (h : Envelope p A d) (f : Box F d d) (g : Box G d d) :
    LocalBound p A (JD.flow F G) (r+s+5) := by
  have h₁ := (hf.derivY h f.y).mul (hg.derivX h g.x) h f.dy.y f.dy.x
  have h₂ := (hf.derivX h f.x).mul (hg.derivY h g.y) h f.dx.y f.dx.x
  exact (h₁.sub h₂ h).weaken h.one (by omega)

theorem LocalBound.pow (hf : LocalBound p A F r) (h : Envelope p A d)
    (f : Box F d d) (n : ℕ) : LocalBound p A (F^n) ((2+r)*n) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero,coeff_one,mul_zero,pow_zero]
    split
    · rw [coeff_one]; split <;> simp
    simp
  | succ n ih =>
    rw [pow_succ']
    exact (hf.mul ih h f.y f.x).weaken h.one (by rw [Nat.mul_succ]; omega)

theorem LocalBound.both (hf : LocalBound p A F 1) (h : Envelope p A d)
    (f : Box F d d) (fU : ∀ j ≤ k, Box (U F j) d d) (hk : 2*k ≤ d) :
    LocalBound p A (U F k) (12*k) ∧ LocalBound p A (V F k) (12*k) := by
  have hd := hf.derivY h f.y
  constructor
  · induction k with
    | zero =>
      intro i j
      rw [U,coeff_X,mul_zero,pow_zero]
      split
      · rw [coeff_one]; split <;> simp
      simp
    | succ k ih =>
      have hb := fU k (by omega)
      have hu := ih (fun j hj => fU j (by omega)) (by omega)
      have h₁ := hd.mul (hf.flow hu h f hb) h f.dy.y f.dy.x
      have h₂ := hf.flow hd h f f.dy
      have hn : v p ((2*k:ℕ):K) ≤ A^1 := by rw [pow_one]; exact h.nat (by omega)
      have hz := (Box.natCast (2*k)).mul hb
      have h₃ := (hu.scalar hn h.one).mul h₂ h
        (hz.y.trans (zero_add d).le) (fun i => (hz.x i).trans (zero_add d).le)
      rw [U,show 12*(k+1) = (11+12*k)+1 by omega]
      exact (h₁.weaken h.one (by omega)).sub (h₃.weaken h.one (by omega)) h
  · exact ((hd.pow h f.dy (2*k)).scalar (h.factorial (by omega)) h.one).weaken h.one
      (by omega)

theorem boundsUV {l : ℝ} (hk : k ≤ 6*B^3) (hl : 1 ≤ l) (hb : Box F B (B^2))
    (hf : BiBound F ((B:ℝ)^7*l)) :
    BiBound (U F k) ((B:ℝ)^11*l) ∧ BiBound (V F k) ((B:ℝ)^11*l) := by
  obtain ⟨u,hu,hf⟩ := hf
  let a := fun p => u p * conv p (B^7)
  have ha : Effective a ((B:ℝ)^7*l + (((B^7:ℕ):ℝ)+1)) :=
    hu.mul (effectiveConv (B^7))
  have hc : Effective (fun p => a p ^ (12*k)) ((B:ℝ)^11*l) := by
    have hl' := zero_le_one.trans hl
    have h₀ : ((B^7:ℕ):ℝ)+1 ≤ 2*(B:ℝ)^7*l := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hl)
      exact_mod_cast (by decide +kernel : B^7+1 ≤ 2*B^7)
    have h₁ : ((12*k:ℕ):ℝ) * (3*(B:ℝ)^7) ≤ (B:ℝ)^11 := by
      exact_mod_cast (Nat.mul_le_mul_right (3*B^7) (Nat.mul_le_mul_left 12 hk)).trans
        (by decide +kernel : 12*(6*B^3)*(3*B^7) ≤ B^11)
    refine ⟨(ha.pow _).one,fun s => ((ha.pow (12*k)).mass s).trans ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hl')
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h₀]
  have hUV (p : Place K) : LocalBound p (a p) (U F k) (12*k) ∧
      LocalBound p (a p) (V F k) (12*k) := by
    have e : Envelope p (a p) (B^7) :=
      ⟨by decide +kernel,le_mul_of_one_le_left (zero_le_one.trans (conv_one p _)) (hu.one p)⟩
    have hf' : LocalBound p (a p) F 1 := by
      intro i j
      rw [pow_one]
      exact (hf p i j).trans
        (le_mul_of_one_le_right (zero_le_one.trans (hu.one p)) (conv_one p _))
    refine hf'.both e (hb.mono (by decide +kernel) (by decide +kernel)) ?_
      ((Nat.mul_le_mul_left 2 hk).trans (by decide +kernel))
    intro j hj
    have h₂ := Nat.mul_le_mul_left 2 (hj.trans hk)
    exact (hb.U j).mono
      ((Nat.add_le_add_left (Nat.mul_le_mul_right B h₂) 1).trans (by decide +kernel))
      ((Nat.mul_le_mul_right (B^2) (Nat.add_le_add_left h₂ 1)).trans (by decide +kernel))
  exact ⟨⟨_,hc,fun p => (hUV p).1⟩, ⟨_,hc,fun p => (hUV p).2⟩⟩

#print axioms boundsUV
end Buchi.S4.Window.NF.RR.JD
