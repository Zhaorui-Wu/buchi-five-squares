import ParamPrimitiveBound
import TraceFromRRCramer

/-! Projective version of the Cramer estimate. The common row majorants
control all coordinates at once, and only the rows of a single chosen
minor contribute to the bound. -/
open Matrix
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K I J T : Type} [Field K] [NumberField K] [Fintype I] [Fintype J] {H : ℝ}

private theorem effectiveFactorial (m : ℕ) :
    Effective (fun p : Place K => if arch p then (m.factorial:ℝ) else 1) ((m:ℝ)^2) where
  one p := by
    split
    · exact_mod_cast (show 1 ≤ m.factorial from Nat.factorial_pos _)
    · exact le_rfl
  mass s := by
    have he (p : Place K) : Real.log (if arch p then (m.factorial:ℝ) else 1) =
        (if arch p then (1:ℝ) else 0) * Real.log (m.factorial:ℝ) := by
      split <;> simp
    simp only [he,← mul_assoc,← Finset.sum_mul,normalized,one_mul]
    have hh : (Nat.factorial m : ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
    apply (Real.log_le_log (by positivity) hh).trans
    rw [Real.log_pow,sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)

theorem Effective.prod (u : J → Place K → ℝ) (hu : ∀ i, Effective (u i) H) :
    Effective (fun p => ∏ i, u i p) ((Fintype.card J:ℝ)*H) where
  one p := Finset.one_le_prod₀ fun i _ => (hu i).one p
  mass s := by
    have he (p : Place K) : Real.log (∏ i, u i p) = ∑ i, Real.log (u i p) :=
      Real.log_prod (fun i _ => (zero_lt_one.trans_le ((hu i).one p)).ne')
    simp only [he,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum fun i _ => (hu i).mass s).trans
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl]

private theorem solutionPrimitiveBound (A : Matrix I J K) (hin : Function.Injective A.mulVec)
    (x : J → K)
    (hA : ∀ i, ∃ u : Place K → ℝ, Effective u H ∧ (∀ p j, v p (A i j) ≤ u p) ∧
      ∀ p, v p (A.mulVec x i) ≤ u p)
    {z : J → ℤ} (hz : Finset.univ.gcd z = 1) {d : K} (hd : d ≠ 0)
    (he : ∀ j, (z j:K) = d * x j) (j : J) :
    |(z j:ℝ)| ≤ Real.exp ((Fintype.card J:ℝ)^2 + Fintype.card J*H) := by
  classical
  obtain ⟨r,hr⟩ := chooseMinor A hin
  let D := A.submatrix r id
  have hdet : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp hr)
  let b := D.mulVec x
  have hx : D.det • x = D.cramer b := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hr)
    change D.mulVec _ = D.mulVec _
    rw [mulVec_smul,mulVec_cramer]
  choose u hu hD hb using fun i => hA (r i)
  refine primitive_bound hz (div_ne_zero hdet hd)
    ((effectiveFactorial _).mul (Effective.prod u hu)) ?_ j
  intro p k
  have h := congrFun hx k
  rw [Pi.smul_apply,smul_eq_mul,cramer_apply] at h
  rw [he,← mul_assoc,div_mul_cancel₀ _ hd,h]
  have hmb := minorBounds (v p) D b (fun i => u i p) (fun i => hD i p)
    (fun i => hb i p) (D.updateCol k b) (.inr ⟨k,rfl⟩)
  split
  · exact hmb.1
  · rename_i hp
    rw [one_mul]
    exact hmb.2 (ultra p (Bool.eq_false_iff.mpr hp))

theorem normalizedPrimitiveBound [Fintype T] (A : Matrix I J K) (hH : 0 ≤ H)
    (hA : ∀ i, ∃ u : Place K → ℝ, Effective u H ∧ ∀ p j, v p (A i j) ≤ u p)
    (r : T → J) (hin : ∀ y, A.mulVec y = 0 → (∀ t, y (r t) = 0) → y = 0)
    (x : J → K) (hx : A.mulVec x = 0) (hb : ∀ t, x (r t) = 0 ∨ x (r t) = 1)
    {z : J → ℤ} (hz : Finset.univ.gcd z = 1) {d : K} (hd : d ≠ 0)
    (he : ∀ j, (z j:K) = d * x j) (j : J) :
    |(z j:ℝ)| ≤ Real.exp ((Fintype.card J:ℝ)^2 + Fintype.card J*H) := by
  classical
  let M : Matrix (I ⊕ T) J K := Matrix.of (Sum.elim A (fun t => Pi.single (r t) 1))
  have ht (y : J → K) (t : T) : M.mulVec y (.inr t) = y (r t) :=
    single_one_dotProduct _ _
  refine solutionPrimitiveBound M ?_ x ?_ hz hd he j
  · intro y z hy
    have hh : M.mulVec (y-z) = 0 := by rw [mulVec_sub,hy,sub_self]
    apply sub_eq_zero.mp
    refine hin _ (funext fun i => congrFun hh (.inl i)) ?_
    intro t
    rw [← ht (y-z) t,hh,Pi.zero_apply]
  · rintro (i|t)
    · obtain ⟨u,hu,hm⟩ := hA i
      refine ⟨u,hu,hm,fun p => ?_⟩
      change v p (A.mulVec x i) ≤ u p
      rw [hx,Pi.zero_apply,map_zero]
      exact zero_le_one.trans (hu.one p)
    · refine ⟨fun _ => 1,⟨fun _ => le_rfl,fun s => by simpa using hH⟩,?_,?_⟩
      · intro p k
        change v p ((Pi.single (r t) (1:K) : J → K) k) ≤ 1
        by_cases h : k = r t <;> simp [h]
      · intro p
        rw [ht]
        rcases hb t with h|h <;> simp [h]

#print axioms normalizedPrimitiveBound
end Buchi.S4.Window.NF.RR
