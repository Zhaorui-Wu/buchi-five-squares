import Small
import Mathlib.SetTheory.Cardinal.Finite

namespace Buchi.S10

variable {ι : Type} [Fintype ι]

/-- Each weighted exponent labels a box of ordinary exponents. -/
private noncomputable def boxes (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    (ι →₀ ℕ) ≃ (ι →₀ ℕ) × (∀ i, Fin (w i)) where
  toFun u := (Finsupp.equivFunOnFinite.symm (fun i => u i / w i),
    fun i => ⟨u i % w i, Nat.mod_lt _ (hw i)⟩)
  invFun a := Finsupp.equivFunOnFinite.symm fun i => (a.2 i).val + a.1 i * w i
  left_inv u := by
    ext i
    change u i % w i + u i / w i * w i = u i
    rw [Nat.mul_comm, Nat.mod_add_div]
  right_inv a := by
    apply Prod.ext
    · ext i
      change ((a.2 i).val + a.1 i * w i) / w i = a.1 i
      rw [Nat.add_mul_div_right _ _ (hw i), Nat.div_eq_of_lt (a.2 i).isLt, Nat.zero_add]
    · funext i
      apply Fin.ext
      change ((a.2 i).val + a.1 i * w i) % w i = (a.2 i).val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (a.2 i).isLt]

private theorem box_card (w : ι → ℕ) (d : ℕ) :
    Nat.card (small w d × (∀ i, Fin (w i))) = Nat.card (small w d) * ∏ i, w i := by
  simp only [Nat.card_prod, Nat.card_pi, Nat.card_fin]

/-- The box covering an ordinary exponent starts at no greater total degree. -/
theorem small_lower (w : ι → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ) :
    Nat.card (small (fun _ : ι => 1) d) ≤ Nat.card (small w d) * ∏ i, w i := by
  have := small_finite w hw d
  rw [← box_card]
  have bound (u : small (fun _ : ι => 1) d) : Finsupp.weight w (boxes w hw u.val).1 ≤ d := by
    refine le_trans ?_ u.property
    simp only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one]
    exact Finset.sum_le_sum (fun i _ => Nat.div_mul_le_self (u.val i) (w i))
  refine Nat.card_le_card_of_injective
    (fun u => (⟨(boxes w hw u.val).1, bound u⟩, (boxes w hw u.val).2)) ?_
  intro u v h
  exact Subtype.ext ((boxes w hw).injective
    (congrArg (fun a : small w d × (∀ i, Fin (w i)) => (a.1.val, a.2)) h))

/-- The far corner of a box adds at most the sum of the maximal remainders. -/
theorem small_upper (w : ι → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ) :
    Nat.card (small w d) * (∏ i, w i) ≤
      Nat.card (small (fun _ : ι => 1) (d + ∑ i, (w i - 1))) := by
  have := small_finite (fun _ : ι => 1) (fun _ => Nat.zero_lt_one) (d + ∑ i, (w i - 1))
  rw [← box_card]
  let f (a : small w d × (∀ i, Fin (w i))) := (boxes w hw).symm (a.1.val, a.2)
  have bound (a : small w d × (∀ i, Fin (w i))) :
      Finsupp.weight (fun _ : ι => 1) (f a) ≤ d + ∑ i, (w i - 1) := by
    refine le_trans ?_ (Nat.add_le_add a.1.property (le_refl _))
    simp only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change (a.2 i).val + a.1.val i * w i ≤ a.1.val i * w i + (w i - 1)
    rw [Nat.add_comm]
    exact Nat.add_le_add (le_refl _) (Nat.le_sub_one_of_lt (a.2 i).isLt)
  refine Nat.card_le_card_of_injective (fun a => ⟨f a, bound a⟩) ?_
  intro a b h
  have he : (a.1.val, a.2) = (b.1.val, b.2) :=
    (boxes w hw).symm.injective (congrArg Subtype.val h)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact Prod.ext (Subtype.ext h₁) h₂

end Buchi.S10
