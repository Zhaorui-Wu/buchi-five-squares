import EntryBound

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {K I : Type} [Field K] [NumberField K] {n m : ℕ}
  {E : IntermediateField ℚ AA} [Algebra E K] {p : Fin n → Polynomial E} {l : ℝ}

/-- Multiply one effective scalar majorant for each coefficient. Testing the
product on each packet of places takes care of all the supports at once. -/
theorem Jet.of_entries {y : PowerSeries K} {k : ℕ} {U : ℝ}
    (h : ∀ t, t ≤ k → absoluteLogHeight (PowerSeries.coeff t y) ≤ U) :
    Jet y k (((k:ℝ)+1)*U) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul]
    refine ⟨_,effectiveScalar _ (h 0 le_rfl),?_⟩
    intro a t ht
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact le_max_right _ _
  | succ k ih =>
    obtain ⟨u,hu,hy⟩ := ih (fun t ht => h t (Nat.le_succ_of_le ht))
    have hw := effectiveScalar _ (h (k+1) le_rfl)
    rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨_,hu.mul hw,fun a t ht => ?_⟩
    rcases Nat.eq_or_lt_of_le ht with rfl|hlt
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left
        (zero_le_one.trans (hw.one a)) (hu.one a))
    exact (hy a t (Nat.le_of_lt_succ hlt)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hu.one a)) (hw.one a))

namespace EntryRows
def Bounded (r : Row K) (l : ℝ) : Prop :=
  0 < r.e ∧ r.order ≤ 6*B^3 ∧
  (∀ α, r.origin = some α → absoluteLogHeight α ≤ (B:ℝ)^5*l) ∧
  ∀ t, t ≤ r.order → absoluteLogHeight (PowerSeries.coeff t r.ordinate) ≤ (B:ℝ)^14*l

theorem rowFromPlane {A : ℤ} (q : Fin n → Polynomial ℤ) (r : Row K)
    (_hn' : 0 < n) (hn : n ≤ B) (hl : 1 ≤ l)
    (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (hd : (planeGram (scaledOver E A q)).det ≠ 0)
    (hα : ∀ z, r.origin = some z → Polynomial.aeval z (planeGram (scaledOver E A q)).det = 0)
    (he : 0 < r.e) (_he' : r.e ≤ B) (hk : r.order ≤ 6*B^3)
    (hpu : r.EntryBound (scaledOver E A q)) : Bounded r l := by
  have hx := fun z hz => discriminantHeight q hn hl hq hA hc hd (hα z hz)
  have hp := localPlaneBound _ hl (scaledControl E q hn hl hq hA hc) hx
  exact ⟨he,hk,hx,hpu l hl hp⟩

theorem below_bounded {r : I → Row K}
    (hr : ∀ i, Bounded (r i) l) : ∀ a, Bounded (below r a) l := by
  intro a
  obtain ⟨he,hk,hα,hy⟩ := hr a.1
  exact ⟨he,a.2.isLt.le.trans hk,hα,fun t ht => hy t (ht.trans a.2.isLt.le)⟩

theorem jetCost {k i j : ℕ} (hl : 1 ≤ l) (hk : k ≤ 6*B^3)
    (hi : i ≤ 4*B^2+8) (hj : j ≤ B) :
    (k:ℝ)+1 + ((i:ℝ)*(k+1+(B:ℝ)^5*l) +
      (j:ℝ)*(k+1+(k+1)*((B:ℝ)^14*l))) ≤ 10*(B:ℝ)^18*l := by
  have h : (k:ℝ)+1 + ((i:ℝ)*(k+1+(B:ℝ)^5) +
      (j:ℝ)*(k+1+(k+1)*(B:ℝ)^14)) ≤ 10*(B:ℝ)^18 := by
    have hw : k+1 + (i*(k+1+B^5) + j*(k+1+(k+1)*B^14)) ≤ 10*B^18 := by
      apply le_trans _ (by decide +kernel :
        6*B^3+1 + ((4*B^2+8)*(6*B^3+1+B^5) +
          B*(6*B^3+1+(6*B^3+1)*B^14)) ≤ 10*B^18)
      gcongr
    exact_mod_cast hw
  have hx : (k:ℝ)+1 ≤ (k+1 : ℝ)*l := le_mul_of_one_le_right (by positivity) hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  calc
    _ ≤ ((k:ℝ)+1)*l + ((i:ℝ)*((k+1)*l+(B:ℝ)^5*l) +
        (j:ℝ)*((k+1)*l+(k+1)*((B:ℝ)^14*l))) := by gcongr
    _ = _ := by ring

theorem system_height (r : I → Row K) (hn : n ≤ B) (hm : m = 4*B^2+8)
    (hl : 1 ≤ l) (hr : ∀ i, Bounded (r i) l) :
    ∀ i c, absoluteLogHeight (system n m r i c) ≤ 10*(B:ℝ)^18*l := by
  intro i c
  obtain ⟨he,hk,hα,hy⟩ := hr i
  have hz : Jet (r i).abscissa (r i).order ((B:ℝ)^5*l) := by
    unfold Row.abscissa
    cases h : (r i).origin with
    | none => exact Jet.one (by positivity)
    | some x => exact Jet.coordinate x he (hα x h)
  exact (((hz.pow c.2.val).mul ((Jet.of_entries hy).pow c.1.val)).shiftHeight
    ((r i).shift m n c.2 c.1) (r i).order le_rfl).trans
      (jetCost hl hk ((Nat.le_of_lt_succ c.2.isLt).trans hm.le) (c.1.isLt.le.trans hn))

#print axioms system_height
#print axioms rowFromPlane
end EntryRows
end Buchi.S4.Window.NF.RR
