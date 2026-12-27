import FirstNullTranslate
import FlowCoeffs

open MvPolynomial
open scoped Ring
namespace Buchi.S7
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B]

private theorem map_derivative (f : A →+* B) (hu : IsUnit (2:A))
    (g : MvPolynomial FlowVar A) : map f (flowD A g) = flowD B (map f g) := by
  have hv (i : FlowVar) : map f (velocity A i) = velocity B i := by
    rcases i with _|(_|i) <;> simp [velocity,rootVar,hu.map_ringInverse f,map_ofNat f 2]
  induction g using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add g h hg hh => simp only [map_add,hg,hh]
  | mul_X g i hg =>
    simp only [map_mul,map_X,Derivation.leibniz,smul_eq_mul,map_add,hg,flowD_X,hv]

/-- An arbitrary base change commutes with the finite flow whenever
the factorials through order 21 are units in the source. -/
theorem map_flowAt (f : A →+* B) (hu : ∀ m ≤ 21, IsUnit (m.factorial : A))
    (T S : A) (Y : Fin 5 → A) (t : A) (j : FlowVar) :
    f (flowAt T S Y t j) = flowAt (f T) (f S) (f ∘ Y) (f t) j := by
  have h2 : IsUnit (2:A) := by simpa [Nat.factorial] using hu 2 (by decide)
  have hd (n : ℕ) : map f ((flowD A)^[n] (X j)) = (flowD B)^[n] (X j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',map_derivative f h2,ih,
        Function.iterate_succ_apply']
  have he : f ∘ flowPoint T S Y = flowPoint (f T) (f S) (f ∘ Y) := by
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [flowAt,flowAt,flow,flow,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [map_mul,map_mul,map_pow,(hu m hm').map_ringInverse f,map_natCast,
    eval₂_comp,he,← eval_map,hd]

variable {K : Type} [CommRing K] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 A

theorem map_shiftedPoint [CharP A p] (hp : 21 < p) (φ : K →+* A) (ψ : A →+* B)
    (T S : W) (Y : Fin 5 → W) (ξ η l : W) (f : MvPolynomial Slot K) :
    ψ (shiftedPoint φ T S Y ξ η l f) =
      shiftedPoint (ψ.comp φ) (flowMap p ψ T) (flowMap p ψ S) (flowMap p ψ ∘ Y)
        (flowMap p ψ ξ) (flowMap p ψ η) (flowMap p ψ l) f := by
  simp only [shiftedPoint,map_slotPoint,shiftT,shiftS,map_sub,map_add,map_mul,flowW_map,
    map_flowAt (flowMap p ψ) (factorial_unit22 p A hp)]

#print axioms map_shiftedPoint
end
end Buchi.S7
