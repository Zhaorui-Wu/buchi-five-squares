import SecondFlatten
import RestoreMultiplicity
import RestoreBudget

open Polynomial
namespace Buchi.S9
noncomputable section

variable {S : Type} [CommRing S] {σ : S →+* S[X]} {s : Set S}
    {F Q : S} {a d : ℕ}

theorem bounded_weaken {t : Set S} (hst : s ⊆ t) (had : a ≤ d)
    (hq : Q ∈ bounded σ s a) : Q ∈ bounded σ t d := by
  apply AddSubmonoid.closure_mono _ hq
  rintro y ⟨g,hg,u,rfl,hu⟩
  exact ⟨g,hst hg,u,rfl,hu.trans had⟩

/-- Keep the multiple of the curve until the final subtraction. -/
def RowMod (σ : S →+* S[X]) (s : Set S) (d : ℕ) (F Q : S) : Prop :=
  ∃ L ∈ bounded σ s d, F ∣ Q - L

theorem RowMod.combine {J : Type} (t : Finset J) (A U : J → S)
    (hq : F ∣ Q - ∑ i ∈ t, A i * U i)
    (ha : ∀ i, (σ (A i)).natDegree ≤ a) (hu : ∀ i, RowMod σ s d F (U i)) :
    RowMod σ s (a+d) F Q := by
  choose L hl hdiv using hu
  refine ⟨∑ i ∈ t, A i * L i, sum_mem (fun i _ => bounded_mul_left (ha i) (hl i)), ?_⟩
  rw [← sub_add_sub_cancel Q (∑ i ∈ t, A i * U i), ← Finset.sum_sub_distrib]
  apply dvd_add hq
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (hdiv i) _

theorem RowMod.clear {A : Type} [CommRing A] [IsDomain A]
    {δ : A →+* A[X]} {t : Set A} {g q : A}
    (h : RowMod δ t d g q) (dq : (δ q).natDegree ≤ d) (hf : δ g ≠ 0) :
    ∃ L W, q = L + g * W ∧ L ∈ bounded δ t d ∧ (δ W).natDegree ≤ d := by
  obtain ⟨L,hl,W,hw⟩ := h
  refine ⟨L,W,sub_eq_iff_eq_add'.mp hw,hl,?_⟩
  by_cases hW : δ W = 0
  · simp [hW]
  have hdeg : (δ (g * W)).natDegree ≤ d := by
    rw [← hw, map_sub]
    exact (natDegree_sub_le _ _).trans (max_le dq (bounded_degree δ t d hl))
  rw [map_mul, natDegree_mul hf hW] at hdeg
  exact (Nat.le_add_left _ _).trans hdeg

variable (k : Type) [Field k] (p : ℕ)

def slotLift : (Slots k 21)[X] →+* PairSlots k 21 :=
  MvPolynomial.C.comp (expand _ (p^21)).toRingHom

theorem pairScale_inj : Function.Injective (pairScale k 21 p) :=
  Function.LeftInverse.injective (g := fun f : (PairSlots k 21)[X] => f.eval 1)
    (raw_at_one _ 21 p (raw_at_one C 21 p (fun _ => eval_C)))

theorem planeLift_inj (hp : 0 < p) : Function.Injective (planeLift k p) :=
  (MvPolynomial.C_injective _ _).comp
    ((expand_injective (pow_pos hp 21)).comp
      (Polynomial.map_injective _ (MvPolynomial.C_injective _ _)))

theorem second_substitution_cost {R P n : ℕ} (hr : 2 ≤ R) (hn : n < R^23 * P) :
    n + R^23 * P ≤ R^24 * P := by
  calc
    _ ≤ R^23 * P + R^23 * P := Nat.add_le_add_right hn.le _
    _ = 2 * (R^23 * P) := (two_mul _).symm
    _ ≤ R * (R^23 * P) := Nat.mul_le_mul_right _ hr
    _ = _ := by rw [← mul_assoc, ← pow_succ']

variable {k p} {J : Type}
variable {R₉ : ℕ}
local notation "P₉" => p ^ 21

set_option maxHeartbeats 1200000 in
/-- Apply the second witness and substitute the lifted rows before bounding the quotient. -/
theorem second_relation (hr₂ : 2 ≤ R₉) (hp : 0 < p) (F : k[X][X]) (hf : Prime F)
    (H : SecondSlots k) (c : ℕ) (U : J → SecondSlots k) (u : J → ℕ)
    (hC : Prime H) (hc : MvPolynomial.IsWeightedHomogeneous (secondWeight p) H c)
    (hCF : flattenSecond k H = F.map MvPolynomial.C)
    {T : Set (PairSlots k 21)}
    (hU : ∀ i, RowMod (pairScale k 21 p) T (R₉^23 * P₉)
      (planeLift k p F) (slotLift k p (flattenSecond k (U i))))
    {n : ℕ} (hw : Witness (secondWeight p) secondRetained H c U u n)
    (hn : n < R₉^23 * P₉) :
    ∃ (Q : k[X][X]) (L W : PairSlots k 21), ¬ F ∣ Q ∧
      planeLift k p Q = L + planeLift k p F * W ∧
      L ∈ bounded (pairScale k 21 p) T (R₉^24 * P₉) ∧
      (pairScale k 21 p (planeLift k p Q)).natDegree ≤ R₉^24 * P₉ ∧
      (pairScale k 21 p W).natDegree ≤ R₉^24 * P₉ := by
  obtain ⟨Q,t,A,W,hq,he,dq,da,_⟩ :=
    witness_second p F (prime_free 21 F hf) H c U u n hC hc hCF hw
  have div : planeLift k p F ∣ planeLift k p Q -
      ∑ i ∈ t, slotLift k p (A i) * slotLift k p (flattenSecond k (U i)) := by
    have e := congrArg (slotLift k p) he
    simp only [map_add,map_sum,map_mul] at e
    exact ⟨slotLift k p W, sub_eq_iff_eq_add'.mpr e⟩
  have hr := RowMod.combine (a := n) t (fun i => slotLift k p (A i))
    (fun i => slotLift k p (flattenSecond k (U i))) div (fun i => (da i).trans (Nat.sub_le _ _)) hU
  have hbound := second_substitution_cost hr₂ hn
  have df : pairScale k 21 p (planeLift k p F) ≠ 0 :=
    (map_ne_zero_iff _ (pairScale_inj k p)).mpr
      ((map_ne_zero_iff _ (planeLift_inj k p hp)).mpr hf.ne_zero)
  have hd : (pairScale k 21 p (planeLift k p Q)).natDegree ≤ n + R₉^23 * P₉ :=
    dq.trans (Nat.le_add_right _ _)
  obtain ⟨L,W',he',hl,dw⟩ := hr.clear hd df
  exact ⟨Q,L,W',hq,he',bounded_weaken (Set.Subset.refl _) hbound hl,
    hd.trans hbound,dw.trans hbound⟩

#print axioms second_relation

end
end Buchi.S9
