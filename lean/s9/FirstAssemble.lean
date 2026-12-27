import FirstMixEval
import GenericZero
import SurvivalBudget

open Polynomial
namespace Buchi.S9
noncomputable section
local notation "R₉" => BuchiS8.R
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21

/- A *finite* witness for the unit ideal on the generic fibre forces an
ordinary non-divisible relation. Both elimination systems are built here. -/
set_option maxHeartbeats 1200000 in
theorem of_unit_rows {E J : Type} [Field E] [Fintype J] (hp : R₉ ^ 22 < p) (z : ℕ)
    (f : MvPolynomial (Increments 21) k)
    (F : k[X][X]) (hl : 0 < F.natDegree) (hf : Prime F)
    (df : ∀ i ∈ F.support, (F.coeff i).natDegree + i < R₉)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 44 * BuchiS8.A * P₉)
    (r : (Slots k 21)[X] →+* E) (hker : ∀ a, r a = 0 ↔ F.map MvPolynomial.C ∣ a)
    (α : J → Increments 21 →₀ ℕ) (hα : ∀ j, wt p (α j) ≤ z * P₉)
    (hunit : Ideal.span (Set.range (fun j => affineRows p f r (α j))) = ⊤)
    {o : Set (PairSlots k 21)} (B : k[X][X]) (hb : B ≠ 0)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉)
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉))
    (lam : ℕ) (ho : ∀ g ∈ o, g ∈ paid p f (lam*P₉)) :
    OrdinaryRelation p (groundPower p 21 F)
      (charged p f (max (z+reserve9+135) (lam+3)*P₉)) (R₉^27) := by
  let _ : Algebra k E := (r.comp (firstGround k)).toAlgebra
  have hr : r.comp (firstGround k) = algebraMap k E := rfl
  let D := RatFunc E
  let t : D := RatFunc.X
  have htt : Transcendental E t := RatFunc.transcendental_X
  obtain ⟨K,_,_,_,_,_,L,_,_,_,_,_,ι,N,hN,hlin⟩ :=
    independent_extension k D (Option (Fin 21) × J) p
  obtain ⟨d,hd,H,hH,hg,hF,ht,hz⟩ :=
    first_cone p F hf (R₉-1) (fun i hi => Nat.le_sub_one_of_lt (df i hi))
  have hr0 : 0 < R₉ := by unfold BuchiS8.R; decide +kernel
  have hdR := hd.trans_lt (Nat.sub_lt hr0 Nat.one_pos)
  have ch := first_chart p r t ι hr hker htt hH hg hF hz hlin
  obtain ⟨U,u,Q,hU,hu,hq,hflat,hlow⟩ := prepare_first p f z α hα hdeg
  have low (j : J) (b : Fin 21 →₀ ℕ) (hb' : Finsupp.weight (rawSide p) b ≤ reserve9*p^21) :
      MvPolynomial.map (algebraMap k K) ((Q j).coeff b) ∈
        Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (U i))) := by
    rw [show (fun i => MvPolynomial.map (algebraMap k K) (U i)) =
      MvPolynomial.map (algebraMap k K) ∘ U from rfl, Set.range_comp, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ (hlow j b hb')
  let s := firstMixSystem p Q N (Fact.out : p.Prime).pos hq low
  have hpow (i : Option (Fin 21) × J) : firstUnit p t i.1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ htt.ne_zero) (pow_ne_zero _ htt.ne_zero)
  have hM := independent_scale hN _ hpow
  let T := fun j => baseY p (algebraMap E D) t⁻¹ (affineRows p f r (α j))
  have hT : Ideal.span (Set.range T) = ⊤ := by
    change Ideal.span (Set.range ((baseY p (algebraMap E D) t⁻¹) ∘
      (fun j => affineRows p f r (α j)))) = ⊤
    rw [Set.range_comp, ← Ideal.map_span,hunit,Ideal.map_top]
  have hD : 44 * BuchiS8.A ≤ 2*R₉ := by unfold BuchiS8.A BuchiS8.R; decide +kernel
  refine from_raw_first p hp (z+reserve9) f F hl hf (fun i hi => (df i hi).le)
    (fun β hβ => (hdeg β hβ).trans (Nat.mul_le_mul_right _ hD)) H d U u (fun i => i.val)
    hH hg hF hU (fun i => i.property) ht hdR hu K s ch hM hT (ρ:=id) ?_ B hb db hB lam ho
  apply Reduction.System.shiftBox_wittRows
  intro W _ g y v l
  exact first_evaluate Q hq hflat r hr t htt.ne_zero ι N g y v l

#print axioms of_unit_rows
end
end Buchi.S9
