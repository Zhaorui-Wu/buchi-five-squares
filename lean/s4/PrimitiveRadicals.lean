import PrimitiveTuple
import PrimitiveFactor
open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF
variable {K J Γ I : Type} [Field K] [NumberField K] [Fintype J] [Fintype Γ] [Fintype I]

omit [NumberField K] in
private theorem subsetProduct {A : Type} [Fintype A] (V : AbsoluteValue K ℝ)
    (f : A → K) (e : I → A) (he : Function.Injective e) :
    V (∏ i, f (e i)) ≤ ∏ j, max 1 (V (f j)) := by
  classical
  rw [map_prod]
  let s := Finset.univ.image e
  apply le_trans _ (Finset.prod_le_prod_of_subset_of_one_le₀
    (Finset.subset_univ s) (fun _ _ => zero_le_one.trans (le_max_left _ _))
    (fun _ _ _ => le_max_left _ _))
  unfold s
  rw [Finset.prod_image he.injOn]
  exact Finset.prod_le_prod₀ (fun i _ => V.nonneg _) (fun i _ => le_max_right _ _)

def sampleVector (r : K) (v : J → K) (u : Γ → K) (i : Option (J ⊕ Γ)) :=
  i.elim r (Sum.elim v u)

/-- No dependence on the number of conjugate products. Every product
uses each shifted first root at most once. -/
theorem radicalHeight (r : K) (x a v : J → K) (u : Γ → K)
    (hv : ∀ j, v j ^ 2 = a j * x j)
    (hu : ∀ g, ∃ d : I → J, Function.Injective d ∧
      u g ^ 2 = ∏ i, (v (d i) - a (d i)))
    {Y : ℝ} (hy : 1 ≤ Y) (hr : absoluteLogHeight r ≤ Y)
    (hx : ∀ j, absoluteLogHeight (x j) ≤ Y) (ha : ∀ j, absoluteLogHeight (a j) ≤ Y) :
    tuple (sampleVector r v u) ≤ Y + Fintype.card J * (5 * Y) := by
  classical
  let f := sampleVector r v (fun j => v j - a j)
  apply le_trans (tupleEnvelope f _ ?_)
  · unfold f
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    change absoluteLogHeight r + ((∑ j, absoluteLogHeight (v j)) +
      ∑ j, absoluteLogHeight (v j - a j)) ≤ _
    rw [← Finset.sum_add_distrib]
    apply add_le_add hr
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => factorBounds x a v hv hy hx ha j)
  · intro V
    have h (t) : V (f t) ≤ ∏ j, max 1 (V (f j)) := by
      simpa using subsetProduct V f (fun _ : Unit => t) (fun _ _ _ => Subsingleton.elim _ _)
    rintro (_ | (j | g))
    · exact h none
    · exact h (some (.inl j))
    · obtain ⟨d,hd,hu'⟩ := hu g
      change V (u g) ≤ _
      by_cases hg : V (u g) ≤ 1
      · exact hg.trans (Finset.one_le_prod₀ (fun _ _ => le_max_left _ _))
      apply le_trans (le_self_pow₀ (le_of_not_ge hg) (by decide : (2:ℕ) ≠ 0))
      rw [← map_pow,hu']
      exact subsetProduct V f (fun i => some (.inr (d i)))
        (fun _ _ h => hd (Sum.inr.inj (Option.some.inj h)))

#print axioms radicalHeight
end Buchi.S4.Window.NF
