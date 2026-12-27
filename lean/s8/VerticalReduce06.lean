import VerticalSlots06
import Bounds
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

theorem vert_steps (remove : PrimeIsAlgClosedCondition_5)
    (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e)
    (hp : 24*e*Nat.factorial 20*(e+1)^20 < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (Q : idealMvPowerSeries K (depInProof 1 21)) (hn : Q ≠ 0)
    (hq : Q ∈ submoduleDep p _ K 1 (e:ℝ)) :
    ∀ t : ℕ, t ≤ 20 → SupportedCondition (idealDep p (2*(t:ℝ)) Q) (seg t) := by
  intro t
  induction t with
  | zero =>
    intro _
    have hh : seg 0 = Set.univ := Set.eq_univ_of_forall (fun x =>
      Nat.le_of_lt_succ (show x.1.2 < 21 from x.2))
    rw [hh, Nat.cast_zero, mul_zero]
    exact initial Q hn
  | succ t ih =>
    intro ht
    have hpos : (top t).1.2 ≠ 0 := by change 20-t ≠ 0; omega
    rw [seg_next t (by omega), Nat.cast_succ, mul_add]
    have step := remove p K 1 20 (seg t) (top t) Q (2*(t:ℝ)) e 1 (e+1) (seg_closed t)
      hpos hq (by decide) he (by simp)
    rw [show 2*(t:ℝ) + 2*1 = 2*(t:ℝ) + 2*((1:ℕ):ℝ) by simp]
    refine step ?_ (ih (by omega))
    rw [seg_count _ (by omega)]
    exact le_trans (Nat.mul_le_mul ((Nat.factorial_le (by omega : t ≤ 20)).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < 24*e)))
      (Nat.pow_le_pow_right (by omega) ht)) hp.le

theorem vert_result (remove : PrimeIsAlgClosedCondition_5) (power : PrimeInfiniteCondition_4)
    (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e)
    (hp : 24*e*Nat.factorial 20*(e+1)^20 < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (Q : idealMvPowerSeries K (depInProof 1 21)) (hn : Q ≠ 0)
    (hq : Q ∈ submoduleDep p _ K 1 (e:ℝ)) :
    ∃ G : MvPolynomial Vert K, G ≠ 0 ∧ G ∈ supported K {top 20} ∧
      G ∈ idealDep p 41 Q ∧ ∀ a ∈ G.support, a (top 20) < p^21 := by
  have h := vert_steps remove p e he hp K Q hn hq 20 le_rfl
  obtain ⟨ρ,R,hr,hnz,hs,hj,hb⟩ := power p K 1 20 (seg 20) Q _ e 1 (e+1)
    (seg_closed 20) hq (by decide) he (by simp) h
  rw [seg_count _ le_rfl] at hb
  rw [show 2*((20:ℕ):ℝ)+((1:ℕ):ℝ) = 41 by norm_num] at hj
  let w := fun i : Vert => p ^ i.1.2
  have hw : ExpCardCondition w R (e * Nat.factorial 20 * (e+1)^20 * p^20 * ρ) := by
    intro a ha
    have hc : asIdealEqP p 1 a ≤ ((e * Nat.factorial 20 * (e+1)^20 * ρ : ℕ):ℝ) := hb ha
    have hh := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ (p:ℝ)^20 by positivity)
    rw [vertWeight, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, Nat.mul_right_comm _ ρ] at hh
    exact hh
  obtain ⟨G,hg,hgS,hgJ,hgB⟩ := contraction p Vert K w (seg 20) _ R ρ _ hr hnz hs hj hw
  have hseg : seg 20 = {top 20} := by
    ext x
    constructor
    · intro hx
      change x.1.2 + 20 ≤ 20 at hx
      exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (show x.1.2 = 20-20 by omega))
    · rintro (hx : x = top 20)
      subst x; exact (show 20-20+20 ≤ 20 by decide)
  rw [hseg] at hgS
  refine ⟨G,hg,hgS,hgJ,?_⟩
  intro a ha
  have hcard : Fintype.card Vert = 21 := by
    let eq : Vert ≃ Fin 21 := ⟨fun i => ⟨i.1.2,i.2⟩, fun i => ⟨(0,i.val),i.isLt⟩,
      fun i => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl), fun _ => rfl⟩
    rw [Fintype.card_congr eq, Fintype.card_fin]
  have hl : a (top 20) ≤ Finsupp.weight w a := by
    rw [Finsupp.weight_apply]
    by_cases hz : a (top 20) = 0
    · rw [hz]; exact Nat.zero_le _
    have ht := Finset.single_le_sum (f := fun i => a i • w i)
      (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hz)
    have hw0 : w (top 20) = 1 := pow_zero _
    rw [hw0, smul_eq_mul, mul_one] at ht
    exact ht
  specialize hgB a ha
  rw [hcard] at hgB
  apply lt_of_le_of_lt (hl.trans hgB)
  rw [pow_succ' p 20]
  have h₁ : (21+2) * (e * Nat.factorial 20 * (e+1)^20 * p^20) ≤
      (24*e*Nat.factorial 20*(e+1)^20) * p^20 := by
    simp only [mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  exact h₁.trans_lt (Nat.mul_lt_mul_of_pos_right hp (pow_pos (Fact.out : p.Prime).pos _))

#print axioms vert_result
end Arithmetic.WittCoordinateVanishing.Buchi06
