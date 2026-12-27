import FirstAssemble
import SurvivorRoot
import ClearedSurvival

open Polynomial
namespace Buchi.S9
noncomputable section
local notation "R₉" => BuchiS8.R
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21

/- The old relation is the output of §8 before clearing. The clearing map
is needed only on the degree/charge window actually used below. -/
set_option maxHeartbeats 800000 in
theorem surviving_lift (hp : R₉ ^ 22 < p)
    (f : MvPolynomial (Increments 21) k)
    (C : k[X][X]) (hl : 0 < C.natDegree) (hf : Prime C)
    (df : ∀ i ∈ C.support, (C.coeff i).natDegree + i < R₉)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 44 * BuchiS8.A * P₉)
    (a lam : ℕ) (ha : reserve9 + 100 ≤ a) (hlam : lam + 3 ≤ a)
    {o : Set (PairSlots k 21)} (B : k[X][X]) (hb : B ≠ 0)
    (db : ∀ i ∈ B.support, (B.coeff i).natDegree + i ≤ R₉)
    (hB : planeLift k p (curveStar P₉ B) ∈ bounded (pairScale k 21 p) o (R₉^24 * P₉))
    (ho : ∀ g ∈ o, g ∈ paid p f (3*(lam+2)*P₉))
    (U : k[X][X]) (hu : ¬ C ∣ U)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i ≤ R₉^27) (D : Set k[X][X])
    (clear : ∀ V : k[X][X], (∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R₉^27) →
      planeLift k p (curveStar P₉ V) ∈ bounded (pairScale k 21 p)
        (charged p f (3*a*P₉)) (R₉^27*P₉) → U*V ∈ D)
    (surv : ∀ V ∈ D, V ≠ 0 → (∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R₉^28) →
      C ∣ V) :
    ∃ (F : k[X][X]), groundPower p 21 F = C ∧ Prime F ∧ 0 < F.natDegree ∧
    (∀ i ∈ F.support, (F.coeff i).natDegree + i < R₉) ∧
    ∃ (E : Type) (_ : Field E) (r : (Slots k 21)[X] →+* E),
      (∀ b, r b = 0 ↔ F.map MvPolynomial.C ∣ b) ∧
      (∀ e : E, ∃ b c, r c ≠ 0 ∧ e = r b / r c) ∧
      ∃ y : Fin 21 → AlgebraicClosure E, ∀ i : Increments 21 →₀ ℕ,
        wt p i ≤ 3*(a-reserve9-100)*P₉ →
        MvPolynomial.eval₂Hom (algebraMap E (AlgebraicClosure E)) y (affineRows p f r i) = 0 := by
  obtain ⟨F,hF,hpos,dF,hCF⟩ := survivor_root p C hf hl df
  obtain ⟨E,_,r,hker,hfrac⟩ := generic_base F hF
  refine ⟨F,hCF,hF,hpos,dF,E,inferInstance,r,hker,hfrac,generic_zero p f r _ ?_⟩
  rintro ⟨J,_,α,hα,hunit⟩
  apply cleared_survival p C hf f a U hu du D clear surv
  rw [← hCF]
  exact ordinary_weaken p _ f (Nat.mul_le_mul_right _ (survival_budget a lam ha hlam)) le_rfl
    (of_unit_rows p hp (3*(a-reserve9-100)) f F hpos hF dF hdeg r hker α hα hunit
      B hb db hB (3*(lam+2)) ho)

#print axioms surviving_lift
end
end Buchi.S9
