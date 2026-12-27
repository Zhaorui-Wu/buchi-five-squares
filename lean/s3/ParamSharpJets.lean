import JetDiffBound
import JetDiffInput
import JetResLocal

/-! A tight budget for the genus-zero rational kernel. We keep constants
explicit instead of rounding each intermediate bound up a full power of B.
This saves three powers by the time we clear all the denominators. -/
open NumberField Polynomial MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR.Sharp
open JD
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] [NumberField K] {n k : ℕ} {l : ℝ}

section
variable {E : IntermediateField ℚ AA} [Algebra E K]

private theorem translateCost (hl : 1 ≤ l) :
    ((B:ℝ)+1) + ((B+(B:ℝ)^2*l) + B*((B:ℝ)^5*l)) ≤ 2*(B:ℝ)^6*l := by
  have h : ((B:ℝ)+1) + ((B+(B:ℝ)^2) + B*(B:ℝ)^5) ≤ 2*(B:ℝ)^6 :=
    by exact_mod_cast (by decide +kernel : (B+1)+((B+B^2)+B*B^5) ≤ 2*B^6)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  linarith only [le_mul_of_one_le_right (show 0 ≤ (B:ℝ)+1+B by positivity) hl]

theorem localPlaneBound (p : Fin n → Polynomial E) (hl : 1 ≤ l)
    (hp : ∀ j, Controlled (p j) 1 B ((B:ℝ)^2*l)) {x : Option K}
    (hx : ∀ α, x = some α → absoluteLogHeight α ≤ (B:ℝ)^5*l) :
    localPlaneHeight p x ≤ 2*(B:ℝ)^6*l := by
  have hv (j : Fin n) (i : ℕ) (q : Place K) :
      v q (((p j).map (algebraMap E K)).coeff i) ≤ archOnly K ((B:ℝ)^2*l) q := by
    rw [coeff_map]
    apply houseLocal
    have h := (hp j).2 i
    rw [coeff_map] at h
    exact h
  have ht := effectiveArch (K := K) (show 0 ≤ (B:ℝ)^2*l by positivity)
  cases x with
  | none =>
    have hy : (B:ℝ)^2*l ≤ 2*(B:ℝ)^6*l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by decide +kernel : B^2 ≤ 2*B^6))
        (zero_le_one.trans hl)
    apply (ht.mono hy).tuple_le
    intro q i
    simp only [localPlane,Option.elim_none,coeff_reflect]
    exact hv _ _ _
  | some α =>
    have hα := effectiveScalar α (hx α rfl)
    have hc := (effectiveConv B).mul (((effectiveArch (K := K)
      (Nat.cast_nonneg B)).mul ht).mul (hα.pow B))
    apply (hc.mono (translateCost hl)).tuple_le
    intro q i
    exact taylorLocal q _ (natDegree_map_le.trans (hp i.1).1) (fun j => hv i.1 j q) α _

end

/-- Both derivative numerators and denominators use the same envelope. -/
theorem derivatives {F : K[X][X]} (hk : k ≤ 6*B^3) (hl : 1 ≤ l) (hb : Box F B (B^2))
    (hf : BiBound F (2*(B:ℝ)^6*l)) :
    ∃ w : Place K → ℝ, Effective w (300*(B:ℝ)^9*l) ∧
      (∀ p i j, v p (((U F k).coeff i).coeff j) ≤ w p) ∧
      (∀ p i j, v p (((V F k).coeff i).coeff j) ≤ w p) := by
  obtain ⟨u,hu,hf⟩ := hf
  let a := fun p => u p * conv p (B^6)
  have ha : Effective a (4*(B:ℝ)^6*l) := by
    apply (hu.mul (effectiveConv _)).mono
    have h₀ : ((B^6:ℕ):ℝ)+1 ≤ 2*(B:ℝ)^6*l := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hl)
      exact_mod_cast (by decide +kernel : B^6+1 ≤ 2*B^6)
    linarith only [h₀]
  have hc : Effective (fun p => a p ^ (12*k)) (300*(B:ℝ)^9*l) := by
    apply (ha.pow _).mono
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
    exact_mod_cast (Nat.mul_le_mul_right (4*B^6) (Nat.mul_le_mul_left 12 hk)).trans
      (by decide +kernel : 12*(6*B^3)*(4*B^6) ≤ 300*B^9)
  have hUV (p : Place K) : LocalBound p (a p) (U F k) (12*k) ∧
      LocalBound p (a p) (V F k) (12*k) := by
    have e : Envelope p (a p) (B^6) :=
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
  exact ⟨_,hc,fun p => (hUV p).1,fun p => (hUV p).2⟩

#print axioms localPlaneBound
#print axioms derivatives
end Buchi.S4.Window.NF.RR.Sharp
