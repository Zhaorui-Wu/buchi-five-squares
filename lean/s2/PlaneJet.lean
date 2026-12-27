import PlaneBalance

/-! Detect the *total* multiplicity at a point by an unramified formal arc.
 No distinctness assumption on the members of the divisor is required. -/
open WeierstrassCurve WeierstrassCurve.Affine PowerSeries
open scoped nonZeroDivisors
noncomputable section
namespace Buchi.S2.PlaneBalance

variable {K : Type} [Field K] {W : Affine K}

theorem maximal {p : W.Point} (h : p ≠ 0) : (pointIdeal p).IsMaximal := by
  rcases p with (_ | ⟨x,y,hp⟩)
  · exact (h rfl).elim
  exact Ideal.Quotient.maximal_of_isField _ <|
    (CoordinateRing.quotientXYIdealEquiv (W' := W) hp.1).toMulEquiv.isField
      (Field.toIsField _)

/-- A power of an invertible maximal ideal covers its next power. -/
theorem adjacent {p : W.Point} (h : p ≠ 0) {n : ℕ} {J : Ideal W.CoordinateRing}
    (lo : pointIdeal p ^ (n+1) ≤ J) (hi : J < pointIdeal p ^ n) :
    J = pointIdeal p ^ (n+1) := by
  let I := pointIdeal p
  let u := pointUnit p ^ n
  have hu : ((I ^ n : Ideal W.CoordinateRing) : Frac W) = u := by
    rw [FractionalIdeal.coeIdeal_pow, coe_pointIdeal, Units.val_pow_eq_pow_val]
  have hb : (J : Frac W) * ↑(u⁻¹) ≤ 1 := calc
    _ ≤ ((I ^ n : Ideal W.CoordinateRing) : Frac W) * ↑(u⁻¹) :=
      mul_le_mul_left (FractionalIdeal.coeIdeal_le_coeIdeal W.FunctionField |>.mpr hi.le) _
    _ = 1 := by rw [hu, Units.mul_inv]
  obtain ⟨H,he⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hb
  have hl : I ≤ H := by
    apply (FractionalIdeal.coeIdeal_le_coeIdeal W.FunctionField).mp
    rw [he]
    calc
      _ = ((I ^ (n+1) : Ideal W.CoordinateRing) : Frac W) * ↑(u⁻¹) := by
        rw [pow_succ', FractionalIdeal.coeIdeal_mul, hu, mul_assoc, Units.mul_inv, mul_one]
      _ ≤ _ := mul_le_mul_left (FractionalIdeal.coeIdeal_le_coeIdeal W.FunctionField |>.mpr lo) _
  have heq : H * I ^ n = J := by
    apply (FractionalIdeal.coeIdeal_inj (K := W.FunctionField)).mp
    rw [FractionalIdeal.coeIdeal_mul, he, hu, mul_assoc, Units.inv_mul,mul_one]
  have hn : H ≠ ⊤ := by
    intro ht
    rw [ht,← Ideal.one_eq_top,one_mul] at heq
    exact hi.ne heq.symm
  rw [← (maximal h).eq_of_le hn hl] at heq
  exact heq.symm.trans (pow_succ' _ _).symm

def jet (γ : W.CoordinateRing →+* K⟦X⟧) (n : ℕ) : Ideal W.CoordinateRing where
  carrier := {x | (n : ℕ∞) ≤ (γ x).order}
  add_mem' := by
    intro x y hx hy
    change (n : ℕ∞) ≤ (γ (x+y)).order
    rw [map_add]
    exact (le_min hx hy).trans (min_order_le_order_add _ _)
  zero_mem' := by simp
  smul_mem' := by
    intro x y hy
    change (n : ℕ∞) ≤ (γ (x*y)).order
    rw [map_mul,order_mul]
    exact le_add_left hy

theorem jet_mem (γ : W.CoordinateRing →+* K⟦X⟧) (n : ℕ) (x : W.CoordinateRing) :
    x ∈ jet γ n ↔ (n : ℕ∞) ≤ (γ x).order := Iff.rfl

theorem jet_eq {p : W.Point} (hp : p ≠ 0)
    (γ : W.CoordinateRing →+* K⟦X⟧)
    (he : ∀ x ∈ pointIdeal p, (γ x).constantCoeff = 0)
    (ht : ∃ x ∈ pointIdeal p, (γ x).order = 1) (n : ℕ) :
    jet γ n = pointIdeal p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top]
    exact top_unique fun x _ => by simp [jet_mem]
  | succ n ih =>
    apply adjacent hp
    · rw [pow_succ',← ih]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      rw [jet_mem,map_mul,order_mul,Nat.cast_succ,add_comm (n : ℕ∞)]
      exact add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr (he a ha)) hb
    rw [← ih]
    refine lt_of_le_of_ne (fun x hx => ?_) ?_
    · rw [jet_mem] at hx ⊢
      exact le_trans (by simp) hx
    intro h
    obtain ⟨x,_,hx⟩ := ht
    have h1 : x^n ∈ jet γ n := by simp [jet_mem, map_pow, order_pow,hx]
    rw [← h] at h1
    simp [jet_mem, map_pow, order_pow,hx] at h1
    exact (not_le.mpr (by exact_mod_cast Nat.lt_succ_self n : (n:ℕ∞) < n + 1)) h1

#print axioms jet_eq

variable [DecidableEq K]

theorem pointIdeal_inj : Function.Injective (pointIdeal (W := W)) := by
  intro p q h
  have he : pointUnit p = pointUnit q := by
    apply Units.ext
    rw [← coe_pointIdeal, ← coe_pointIdeal, h]
  apply Affine.Point.toClass_injective
  have e (x : W.Point) : Affine.Point.toClass x =
      Additive.ofMul (ClassGroup.mk W.FunctionField (pointUnit x)) := by
    simpa using class_places ({x} : Multiset W.Point)
  rw [e, e q, he]

variable {ι : Type} [Fintype ι] [DecidableEq W.Point]

/-- Merge all branches landing at one point, with the center contribution included. -/
def weight (k : ℕ) (T : W.Point) (n : ι → ℕ) (q : ι → W.Point) (p : W.Point) :=
  (if T = p then k else 0) + ∑ i with q i = p, n i

omit [DecidableEq K] in
theorem grouped (k : ℕ) (T : W.Point) (n : ι → ℕ) (q : ι → W.Point) :
    pointIdeal T ^ k * ∏ i, pointIdeal (q i) ^ n i =
      ∏ p ∈ insert T (Finset.univ.image q), pointIdeal p ^ weight k T n q p := by
  let S := insert T (Finset.univ.image q)
  have ha (i : ι) (_ : i ∈ Finset.univ) : q i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp only [weight, pow_add, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single_of_mem T (Finset.mem_insert_self _ _)]
    · simp
    intro p _ hp
    rw [ite_eq_right (Ne.symm hp),pow_zero]
  rw [← Finset.prod_fiberwise_of_maps_to ha (fun i => pointIdeal (q i) ^ n i)]
  apply Finset.prod_congr rfl
  intro p _
  rw [Finset.prod_congr rfl (g := fun i => pointIdeal p ^ n i)
    (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
  exact (Finset.prod_pow_eq_pow_sum _ _ _)

theorem mem_of_jets (k : ℕ) {T : W.Point} (ht : T ≠ 0)
    (n : ι → ℕ) (q : ι → W.Point) (hq : ∀ i, q i ≠ 0)
    (f : W.CoordinateRing)
    (h : ∀ p ∈ insert T (Finset.univ.image q), ∃ γ : W.CoordinateRing →+* K⟦X⟧,
      (∀ x ∈ pointIdeal p, (γ x).constantCoeff = 0) ∧
      (∃ x ∈ pointIdeal p, (γ x).order = 1) ∧
      (weight k T n q p : ℕ∞) ≤ (γ f).order) :
    f ∈ pointIdeal T ^ k * ∏ i, pointIdeal (q i) ^ n i := by
  have hn (p : W.Point) (hp : p ∈ insert T (Finset.univ.image q)) : p ≠ 0 := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hq i
  rw [grouped, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Ideal.mem_iInf]
    intro p hp
    obtain ⟨γ,he,hu,hf⟩ := h p hp
    rw [← jet_eq (hn p hp) γ he hu]
    exact hf
  intro p hp r hr hne
  let := maximal (hn p hp)
  let := maximal (hn r hr)
  exact (Ideal.isCoprime_of_isMaximal (pointIdeal_inj.ne hne)).pow

#print axioms mem_of_jets
end Buchi.S2.PlaneBalance
