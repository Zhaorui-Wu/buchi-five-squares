import ProjectChoiceCount

open IntermediateField Module
namespace Buchi.S2.ProjectChoice

variable {F E k P : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Field k]

/-- Boundary vectors are homogeneous, not necessarily normalized or
distinct. The first conclusion also prevents base points on x = 0. -/
structure BoundaryGood (t : ℕ) (a : P → Fin 5 → k) (i : Fin 5) : Prop where
  nonzero : ∀ p, Z t (a p) ≠ 0
  slope : ∀ p q, a p i ≠ 0 → a q i ≠ 0 →
    Z t (a p) / a p i = Z t (a q) / a q i →
      ∀ j, a p j / a p i = a q j / a q i

/-- This also covers the case that only one of the two x-coordinates
is known to be nonzero: equality of projected directions then forces both. -/
theorem BoundaryGood.separates {t : ℕ} {a : P → Fin 5 → k} {i : Fin 5}
    (h : BoundaryGood t a i) {p q : P} (hp : a p i ≠ 0)
    (hne : ∃ j, a p j * a q i ≠ a q j * a p i) :
    Z t (a p) * a q i ≠ Z t (a q) * a p i := by
  intro he
  have hq : a q i ≠ 0 := by
    intro hz
    exact mul_ne_zero (h.nonzero q) hp (by rw [← he, hz, mul_zero])
  obtain ⟨j,hj⟩ := hne
  exact hj ((div_eq_div_iff hp hq).mp
    (h.slope p q hp hq ((div_eq_div_iff hp hq).mpr he) j))

variable [CharZero k] [Fintype P]

/-- The actual coefficients of the chosen projection are 1,t,t²,t³,t⁴.
The ground field F here plays the role of ℚ(x). -/
theorem choose {d m : ℕ} (y : Fin 5 → E) (hgen : adjoin F (Set.range y) = ⊤)
    (a : P → Fin 5 → k) (ha : ∀ p, a p ≠ 0) (i : Fin 5)
    (he : finrank F E ≤ d) (hp : Fintype.card P ≤ d) (hd : d ≤ 8*m) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ U m ∧ F⟮Z t y⟯ = ⊤ ∧
      Function.Injective (fun σ : E →ₐ[F] AlgebraicClosure E => σ (Z t y)) ∧
      BoundaryGood t a i := by
  classical
  let L := AlgebraicClosure E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let e := fun (σ : E →ₐ[F] L) (j : Fin 5) => σ (y j)
  let c := fun (p : P) (j : Fin 5) => a p j / a p i
  have hcard : Fintype.card (E →ₐ[F] L) ≤ d := by rwa [AlgHom.card F E L]
  obtain ⟨s,hs,good⟩ := exceptions (U m) hcard hp e a c ha
  have hlt : s.card < (Finset.Icc 1 (U m)).card := by
    simpa [Nat.card_Icc] using hs.trans_lt (budget hd)
  obtain ⟨t,ht,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hsep,hbdry,hz⟩ := good t ht hnot
  have hσ : Function.Injective (fun σ : E →ₐ[F] L => σ (Z t y)) := by
    intro σ τ h
    have heq : e σ = e τ := by
      apply hsep
      simpa only [e, Z, map_sum, map_mul, map_pow, map_natCast] using h
    apply AlgHom.ext_of_adjoin_eq_top (adjoin_eq_top_iff.mp hgen)
    rintro _ ⟨j,rfl⟩
    exact congrFun heq j
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_Icc.mp ht
  refine ⟨t, ht₁, ht₂, ?_, hσ, hz, ?_⟩
  · let φ : E →ₐ[F] L := IsScalarTower.toAlgHom F E L
    exact (Field.primitive_element_iff_algHom_eq_of_eval F L
      (fun _ => IsAlgClosed.splits _) _ φ).mpr (fun _ h => hσ h)
  · intro p q _ _ h j
    refine congrFun (hbdry p q ?_) j
    unfold c
    rw [Z_div, Z_div]
    exact h

#print axioms choose
end Buchi.S2.ProjectChoice
