import BoxSystem
import BoxSpecialize

open MvPolynomial
namespace Buchi.S9.Reduction.System
noncomputable section
variable {ι σ τ k K L : Type*} [Fintype ι] [DecidableEq ι]
    [Field k] [Field K] [IsAlgClosed K] [Field L] [Infinite L]
    {a v r : ι → ℕ} {w : σ → ℕ} {P D : ℕ} {I : Ideal (MvPolynomial σ k)}
    {H : MvPolynomial σ k} {S : Set σ}

/-- Passing to the generic point of the retained coordinates. Only generator
    images are tested for scalarity or zero constant term. -/
structure Chart (H : MvPolynomial σ k) (S : Set σ) (φ : MvPolynomial σ k →+* MvPolynomial τ L) : Prop where
  ker : ∀ f, φ f = 0 ↔ H ∣ f
  const : ∀ b, φ (C b) = C (eval 0 (φ (C b)))
  keep : ∀ j ∈ S, φ (X j) = C (eval 0 (φ (X j)))
  erase : ∀ j ∉ S, eval 0 (φ (X j)) = 0

variable {φ : MvPolynomial σ k →+* MvPolynomial τ L}

theorem Chart.constant_lift (ch : Chart H S φ) {g : MvPolynomial σ k} {c : L}
    (he : φ g = C c) (hc : c ≠ 0) : ∃ q, ¬ H ∣ g ∧ q ∈ supported k S ∧ H ∣ q - g := by
  classical
  let π : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    aeval (fun j => if j ∈ S then X j else 0)
  have hh : φ.comp π.toRingHom = (C.comp (eval 0)).comp φ := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro b
      simpa [π] using ch.const b
    · intro j
      by_cases hj : j ∈ S
      · simpa [π,hj] using ch.keep j hj
      · have h := ch.erase j hj
        simp at h
        simp [π,hj,h]
  refine ⟨π g, ?_, ?_, ?_⟩
  · rw [← ch.ker,he]
    exact fun hz => hc (by simpa using congrArg (eval (0 : τ → L)) hz)
  · clear he
    induction g using MvPolynomial.induction_on with
    | C b =>
      simpa [π,algebraMap_eq] using (supported k S).algebraMap_mem b
    | add f g hf hg =>
      rw [map_add]
      exact add_mem hf hg
    | mul_X f j hf =>
      rw [map_mul]
      apply mul_mem hf
      by_cases h : j ∈ S <;> simp [π,h]
  · rw [← ch.ker, map_sub, sub_eq_zero]
    change (φ.comp π.toRingHom) g = φ g
    rw [hh,RingHom.comp_apply,RingHom.comp_apply,he,eval_C]

variable (s : System a v r w P D I)
def Avoid (φ : MvPolynomial σ k →+* MvPolynomial τ L)
    (V : ValuationSubring K) (i : L →+* V) (u : V) : Prop :=
  ∀ z : τ → V, ¬ ∃ x : ι → K,
    (∀ j, x j ^ a j = ∑ b ∈ s.T j, boxAtPole φ V i u z (s.F j b) * ∏ l, x l ^ b l) ∧
    (∑ b ∈ s.U, boxAtPole φ V i u z (s.A b) * ∏ l, x l ^ b l) = 0

theorem scalar_of_avoid (h : Chart H S φ)
    {V : ValuationSubring K} {i : L →+* V} {u : V}
    (hu : u ≠ 0) (hμ : u ∈ IsLocalRing.maximalIdeal V) (ha : s.Avoid φ V i u) :
    s.Scalar H S := by
  obtain ⟨n,c,he,hc⟩ := box_scalar_coeff (T₀ := s.U) (F₀ := s.A)
    s.normal s.matrix s.lower s.base_eq s.rec_eq (fun _ _ => rfl) φ V i u hu hμ ha
  exact ⟨n,h.constant_lift he hc⟩

#print axioms scalar_of_avoid
end
end Buchi.S9.Reduction.System
