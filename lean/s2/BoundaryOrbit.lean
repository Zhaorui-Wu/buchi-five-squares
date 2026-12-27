import BoundaryFactors

/-! A single extra test vector can be included in the projection
budget. Choosing that vector separately for each proposed conjugate
turns coverage of the projected roots into coverage of the orbit. -/

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S3.Param MvPolynomial
open IntermediateField Module
open scoped Classical
namespace Buchi.S2.BoundaryOrbit
open ProjectChoice BoundaryFactors
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Gal" => AA ≃ₐ[ℚ] AA

private theorem budget_extra {d m : ℕ} (hd : d ≤ 8*m) :
    4 * (2 * (d+1).choose 2 + (d+1)) < U m := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, U]
  have h : 2 * ((d+1)*d / 2) ≤ (d+1)*d := Nat.mul_div_le _ _
  have hs : 4 * (2 * ((d+1)*d / 2) + (d+1)) < 8*d^2+10 := by
    cases d <;> nlinarith
  exact hs.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hd 2)) _)

variable {K E k I : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Field k] [CharZero k] [Fintype I] {d m : ℕ}

/-- A parameter depending on b whose projection detects equality
with any row, up to common scaling. -/
theorem choose_extra (y : Fin 5 → E) (hgen : adjoin K (Set.range y) = ⊤)
    (a : I → Fin 5 → k) (b : Fin 5 → k) (i : Fin 5)
    (ha : ∀ p, a p i ≠ 0) (hb : b i ≠ 0) (he : finrank K E ≤ d)
    (hp : Fintype.card I ≤ d) (hd : d ≤ 8*m) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ U m ∧ K⟮Z t y⟯ = ⊤ ∧ BoundaryGood t a i ∧
      ∀ p, Z t (a p) / a p i = Z t b / b i → ∀ j, a p j / a p i = b j / b i := by
  let L := AlgebraicClosure E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let e := fun (σ : E →ₐ[K] L) (j : Fin 5) => σ (y j)
  let r : Option I → Fin 5 → k := fun p => p.elim b a
  let c := fun (p : Option I) (j : Fin 5) => r p j / r p i
  have hr : ∀ p, r p ≠ 0 := by
    rintro (_|p) h
    · exact hb (congrFun h i)
    · exact ha p (congrFun h i)
  have hcard : Fintype.card (E →ₐ[K] L) ≤ d+1 := by
    rw [AlgHom.card K E L]
    omega
  have hopt : Fintype.card (Option I) ≤ d+1 := by simpa using hp
  obtain ⟨s,hs,good⟩ := exceptions (U m) hcard hopt e r c hr
  have hlt : s.card < (Finset.Icc 1 (U m)).card := by
    simpa [Nat.card_Icc] using hs.trans_lt (budget_extra hd)
  obtain ⟨t,ht,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hsep,hbdry,hz⟩ := good t ht hnot
  have hσ : Function.Injective (fun σ : E →ₐ[K] L => σ (Z t y)) := by
    intro σ τ h
    have heq : e σ = e τ := by
      apply hsep
      simpa only [e, Z, map_sum, map_mul, map_pow, map_natCast] using h
    apply AlgHom.ext_of_adjoin_eq_top (adjoin_eq_top_iff.mp hgen)
    rintro _ ⟨j,rfl⟩
    exact congrFun heq j
  have hpair (p q : Option I) (h : Z t (r p) / r p i = Z t (r q) / r q i) :
      ∀ j, r p j / r p i = r q j / r q i := by
    intro j
    refine congrFun (hbdry p q ?_) j
    unfold c
    rw [Z_div, Z_div]
    exact h
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_Icc.mp ht
  refine ⟨t, ht₁, ht₂, ?_, ⟨fun p => hz (some p), fun p q _ _ =>
    hpair (some p) (some q)⟩, fun p => hpair (some p) none⟩
  let φ : E →ₐ[K] L := IsScalarTower.toAlgHom K E L
  exact (Field.primitive_element_iff_algHom_eq_of_eval K L
    (fun _ => IsAlgClosed.splits _) _ φ).mpr (fun _ h => hσ h)

variable {ι : Type} [Fintype ι] {P : ι → FourBranch AA} {i : Fin 5}
  {t : ℕ} {F : Binary} {Y : Fin 5 → AA}

def Factors (P : ι → FourBranch AA) (i : Fin 5) (t : ℕ) (F : Binary) : Prop :=
  ∃ c : AA, c ≠ 0 ∧ MvPolynomial.map (algebraMap ℤ AA) (top F) = C c * ∏ p,
    (C (FourBranch.residue P p i) * X 1 -
      C (Z t (FourBranch.residue P p)) * X 0) ^ weight P p

theorem Factors.hits (h : Factors P i t F) (hi : ∀ p, boundaryRows P p i ≠ 0) :
    HitsProjection (top F) (X 0) (X 1) (boundaryRows P) i t := by
  obtain ⟨_,hc,hf⟩ := h
  exact hits_of_factors hi hc hf

theorem Factors.root (h : Factors P i t F) (q : BoundaryIndex P) :
    aeval ![boundaryRows P q i, Z t (boundaryRows P q)] (top F) = 0 := by
  obtain ⟨c,_,hf⟩ := h
  rw [aeval_def, eval₂_eq_eval_map, hf, map_mul, map_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ q.val) ?_)
  have hn : weight P q.val ≠ 0 := by
    intro hz
    apply q.property
    simpa [weight,FourBranch.mult] using hz
  simp only [map_pow, map_sub, map_mul, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, boundaryRows]
  rw [mul_comm, sub_self, zero_pow hn]

private theorem conjugate_root {a : Fin 5 → AA} (σ : Gal)
    (h : aeval ![a i, Z t a] F = 0) :
    aeval ![conjugates a σ i, Z t (conjugates a σ)] F = 0 := by
  let f := σ.toAlgHom.toRingHom.toIntAlgHom
  have he := comp_aeval_apply ![a i, Z t a] f F
  have heq : (fun j => f (![a i, Z t a] j)) =
      ![conjugates a σ i, Z t (conjugates a σ)] := by
    funext j
    fin_cases j
    · rfl
    · exact (Z_conjugate a t σ).symm
  rw [← heq]
  exact he.symm.trans ((congrArg f h).trans (map_zero f))

/-- One actual branch supplies a root of each integral form. Since
its conjugate is also a root, separation against one extra row forces
that conjugate to occur among the actual branches. -/
theorem full_of_hits (y : Fin 5 → E) (hgen : adjoin K (Set.range y) = ⊤)
    (q : BoundaryIndex P) (hi : ∀ p, boundaryRows P p i ≠ 0)
    (he : finrank K E ≤ d) (hp : Fintype.card (BoundaryIndex P) ≤ d) (hd : d ≤ 8*m)
    (hh : ∀ t, 1 ≤ t → t ≤ U m → K⟮Z t y⟯ = ⊤ → BoundaryGood t (boundaryRows P) i →
      ∃ W : Binary, aeval ![boundaryRows P q i, Z t (boundaryRows P q)] W = 0 ∧
        HitsProjection W (X 0) (X 1) (boundaryRows P) i t) :
    FullOrbit P (boundaryRows P q) := by
  intro σ
  let b := conjugates (boundaryRows P q) σ
  have hb : b i ≠ 0 := (map_ne_zero σ).mpr (hi q)
  obtain ⟨t,ht,hu,hg,hgood,hsep⟩ := choose_extra y hgen (boundaryRows P) b i hi hb he hp hd
  obtain ⟨W,hW,hit⟩ := hh t ht hu hg hgood
  obtain ⟨p,c,hc,hx,hs⟩ := hit (b i) (Z t b) (.inl hb) (conjugate_root σ hW)
  rw [aeval_X, Matrix.cons_val_zero] at hx
  rw [aeval_X, Matrix.cons_val_one] at hs
  change Z t b = c * Z t (boundaryRows P p) at hs
  have heq := hsep p (by rw [hs, hx, mul_div_mul_left _ _ hc])
  refine ⟨p.val,p.property,boundaryRows P p i / b i,div_ne_zero (hi p) hb,fun j => ?_⟩
  change boundaryRows P p j = boundaryRows P p i / b i * b j
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm (boundaryRows P p i)]
  exact (div_eq_div_iff (hi p) hb).mp (heq j)

omit [Fintype ι] in
theorem full_of_row (ho : GaloisRows P Y) {q : BoundaryIndex P}
    (hf : FullOrbit P (boundaryRows P q)) : FullOrbit P Y := by
  obtain ⟨τ,c,hc,hq⟩ := ho q.val q.property
  intro σ
  let e := τ.symm.trans σ
  obtain ⟨p,hp,b,hb,he⟩ := hf e
  refine ⟨p,hp,b * e c,mul_ne_zero hb ((map_ne_zero e).mpr hc),fun j => ?_⟩
  have hr : boundaryRows P q j = c * τ (Y j) := hq j
  have h : FourBranch.residue P p j = b * e (boundaryRows P q j) := he j
  rw [h,hr,map_mul,← mul_assoc]
  change b * e c * σ (τ.symm (τ (Y j))) = b * e c * σ (Y j)
  rw [τ.symm_apply_apply]

theorem full_of_factors (y : Fin 5 → E) (hgen : adjoin K (Set.range y) = ⊤)
    (q : BoundaryIndex P) (ho : GaloisRows P Y) (hi : ∀ p, boundaryRows P p i ≠ 0)
    (he : finrank K E ≤ d) (hp : Fintype.card (BoundaryIndex P) ≤ d) (hd : d ≤ 8*m)
    (hf : ∀ t, 1 ≤ t → t ≤ U m → K⟮Z t y⟯ = ⊤ → BoundaryGood t (boundaryRows P) i →
      ∃ F, Factors P i t F) :
    FullOrbit P Y := by
  refine full_of_row ho (q := q) (full_of_hits y hgen q hi he hp hd ?_)
  intro t ht hu hg hb
  obtain ⟨F,hF⟩ := hf t ht hu hg hb
  exact ⟨top F,hF.root q,hF.hits hi⟩

#print axioms full_of_factors
end
end Buchi.S2.BoundaryOrbit
