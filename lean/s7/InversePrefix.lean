import FlowCoeffs

open MvPolynomial
open scoped Ring
namespace Buchi.S7
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B]

private theorem inverse_fixed (f : A →+* A) {a : A} (h : f a = a) :
    f a⁻¹ʳ = a⁻¹ʳ := by
  by_cases hu : IsUnit a
  · rw [hu.map_ringInverse f,h]
  · rw [Ring.inverse_non_unit _ hu,map_zero]

private theorem derivative_equivariant (f : A →+* A) (g : MvPolynomial FlowVar A) :
    map f (flowD A g) = flowD A (map f g) := by
  have hv (i : FlowVar) : map f (velocity A i) = velocity A i := by
    rcases i with _|(_|i) <;> simp [velocity,rootVar,inverse_fixed f (map_ofNat f 2)]
  induction g using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add g h hg hh => simp only [map_add,hg,hh]
  | mul_X g i hg =>
    simp only [map_mul,map_X,Derivation.leibniz,smul_eq_mul,map_add,hg,flowD_X,hv]

/-- The coefficients of the flow are fixed by every endomorphism fixing
the original slots; only its time argument depends on increments. -/
private theorem fixed_flowCoeff (f : A →+* A) (T S : A) (Y : Fin 5 → A)
    (ht : f T = T) (hs : f S = S) (hy : ∀ j, f (Y j) = Y j) (m : ℕ) :
    f (flowCoeff T S Y m) = flowCoeff T S Y m := by
  have hd (n : ℕ) : map f ((flowD A)^[n] (X (some none))) =
      (flowD A)^[n] (X (some none)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',derivative_equivariant,ih]
  have he : f ∘ flowPoint T S Y = flowPoint T S Y := by
    funext i
    rcases i with _|(_|i) <;> simp [flowPoint,ht,hs,hy]
  rw [flowCoeff, map_mul, inverse_fixed f (map_natCast f _), eval₂_comp, he,
    ← eval_map, hd]

/-- A full and a linearized increment, prior to slot extraction. -/
def fullInc (T S : A) (Y : Fin 5 → A) (η ξ l : A) (b : Bool) : A :=
  if b then shiftS T (flowAt T S Y ξ (some none)) η l - S
  else shiftT T (flowAt T S Y ξ (some none)) η - T

def linInc (T S : A) (Y : Fin 5 → A) (η ξ l : A) (b : Bool) : A :=
  if b then flowW T S 1 * η + flowW T S 0 * l + flowB Y * ξ else -(flowW T S 1) * η

theorem prefix_increments (f : A →+* A) (τ : A →+* B)
    (T S : A) (Y : Fin 5 → A) (η ξ l : A) (b : Bool)
    (ht : f T = T) (hs : f S = S) (hy : ∀ j, f (Y j) = Y j)
    (hη : τ (f η) = τ η) (hξ : τ (f ξ) = τ ξ) (hl : τ (f l) = τ l) :
    τ (f (fullInc T S Y η ξ l b)) = τ (fullInc T S Y η ξ l b) ∧
    τ (f (linInc T S Y η ξ l b)) = τ (linInc T S Y η ξ l b) := by
  have hflow : τ (f (flowAt T S Y ξ (some none))) = τ (flowAt T S Y ξ (some none)) := by
    change τ (f (∑ j ∈ Finset.range (21+1), flowCoeff T S Y j * ξ^j)) =
      τ (∑ j ∈ Finset.range (21+1), flowCoeff T S Y j * ξ^j)
    simp only [map_sum,map_mul,map_pow,fixed_flowCoeff f T S Y ht hs hy,hξ]
  have hW (i : Fin 5) :
      τ (f (flowW T (flowAt T S Y ξ (some none)) i)) =
      τ (flowW T (flowAt T S Y ξ (some none)) i) := by
    rw [flowW_map,ht,flowW_map,flowW_map,hflow]
  have hW' (i : Fin 5) : f (flowW T S i) = flowW T S i := by rw [flowW_map,ht,hs]
  have hB : f (flowB Y) = flowB Y := by
    rw [flowB_map, show f ∘ Y = Y from funext hy]
  cases b <;> simp only [fullInc,linInc,Bool.false_eq_true,↓reduceIte,shiftT,shiftS,
    map_sub,map_add,map_mul,map_neg,ht,hs,hη,hξ,hl,hB,hW',hflow,hW,and_self]

theorem quadratic_factor (f : A →+* B)
    (T S : A) (Y : Fin 5 → A) (η ξ l : A) (b : Bool) (z : B)
    (he : z ∣ f η) (ht : z ∣ f ξ) (hl : z ∣ f l) :
    z ^ 2 ∣ f (fullInc T S Y η ξ l b - linInc T S Y η ξ l b) := by
  obtain ⟨a,u,c,hU,hV⟩ := flow_tangent T S Y ξ η l
  have h1 : z ^ 2 ∣ f (ξ * η * a) := by
    rw [map_mul,map_mul,pow_two]
    exact dvd_mul_of_dvd_left (mul_dvd_mul ht he) _
  cases b
  · simp only [fullInc,linInc,Bool.false_eq_true,ite_false,hU,sub_sub_cancel_left,map_neg]
    exact dvd_neg.mpr h1
  · rw [fullInc,linInc,ite_eq_left rfl,ite_eq_left rfl,hV]
    rw [show ∀ x y z t : A, x + y + z + t - x = y + z + t by intros; abel,
      map_add,map_add]
    refine dvd_add (dvd_add h1 ?_) ?_
    · rw [map_mul,map_mul,pow_two]
      exact dvd_mul_of_dvd_left (mul_dvd_mul ht hl) _
    · rw [map_mul,map_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _

#print axioms prefix_increments
#print axioms quadratic_factor
end
end Buchi.S7
