import WindowRatios
import WindowRelation

open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel

namespace Buchi.S4.Window
noncomputable section

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
local notation "K" => AlgebraicNumbers

/-- Transport the relation to rational power series, where automorphisms
act on coefficients alone, then use injectivity of both embeddings. -/
theorem conjugateRelation {x y : Ω} {p : MvPolynomial (Fin 2) K}
    (ι : Ω →+* LaurentSeries K)
    (hι : ∀ a : K, ι (algebraMap K Ω a) = HahnSeries.C a) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    (hr : aeval ![x,y] p = 0) (σ : K ≃ₐ[ℚ] K) :
    aeval ![x,y] (map σ.toRingEquiv.toRingHom p) = 0 := by
  let j := HahnSeries.ofPowerSeries ℤ K
  let d := PowerSeries.map (algebraMap ℚ K)
  let l := eval₂Hom PowerSeries.C ![d s, d t]
  let f := σ.toRingEquiv.toRingHom
  have e : ι.comp (aeval ![x,y] : MvPolynomial (Fin 2) K →ₐ[K] Ω).toRingHom =
      j.comp l := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
        hι, l, eval₂Hom_C]
      exact (PowerSeries.coe_C a).symm
    · intro i
      fin_cases i
      · simp [l]
        exact hs
      · simp [l]
        exact ht
  have he (q : MvPolynomial (Fin 2) K) :
      aeval ![x,y] q = 0 ↔ l q = 0 := by
    rw [← (map_eq_zero_iff ι ι.injective), ←
      (map_eq_zero_iff j (HahnSeries.ofPowerSeries_injective) (x := l q))]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun e q))
  have hf (w : PowerSeries ℚ) : PowerSeries.map f (d w) = d w := by
    ext n
    simp only [d, PowerSeries.coeff_map]
    exact σ.commutes _
  have hm : (PowerSeries.map f).comp l = l.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [l]
    · intro i
      fin_cases i <;> simp [l, hf]
  apply (he _).mpr
  change l (MvPolynomial.map f p) = 0
  rw [← RingHom.comp_apply, ← hm, RingHom.comp_apply, (he p).mp hr, map_zero]


variable [submoduleInProof_4 K Ω]

/-- Normalization fixes the scalar ambiguity in every Galois conjugate. -/
theorem descendRelation {x y : Ω} (hx : Transcendental K x)
    (hy : y ∈ pImpl (natDegreeBound K x)⁻)
    (ι : Ω →+* LaurentSeries K)
    (hι : ∀ a : K, ι (algebraMap K Ω a) = HahnSeries.C a) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t) :
    ∃ G : MvPolynomial (Fin 2) ℚ, Irreducible (map (algebraMap ℚ K) G) ∧
      aeval ![x,y] (map (algebraMap ℚ K) G) = 0 := by
  classical
  obtain ⟨p,hi,hr⟩ := geometricRelation (y := y) hx
  obtain ⟨j, hj⟩ := support_nonempty.mpr hi.ne_zero
  have hn := mem_support_iff.mp hj
  let u := MvPolynomial.C (σ := Fin 2) (p.coeff j)⁻¹
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)).map MvPolynomial.C
  let q := u * p
  have hi' : Irreducible q := by
    rw [show q = u * p from rfl, mul_comm, irreducible_mul_isUnit hu]
    exact hi
  have hq : q.coeff j = 1 := by
    rw [show q = MvPolynomial.C (p.coeff j)⁻¹ * p from rfl, coeff_C_mul, inv_mul_cancel₀ hn]
  have hr' : aeval ![x,y] q = 0 := by simp [q, hr]
  obtain ⟨P, _, hP⟩ := integerGrid hx 1
  have hs' := sampleRegular (pairPoles hx hy) (P 0) (hP 0).1
  have hfix (σ : K ≃ₐ[ℚ] K) : map σ.toRingEquiv.toRingHom q = q := by
    have hdeg : (map σ.toRingEquiv.toRingHom q).totalDegree ≤ q.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    have hm := conjugateRelation ι hι hs ht hr' σ
    obtain ⟨b, hb⟩ := smallRelation (v := ![x,y]) hx (P 0) hs' hi' hr' hdeg hm
    have he := congrArg (fun r : MvPolynomial (Fin 2) K => r.coeff j) hb
    simp only [coeff_map, hq, map_one, coeff_smul, smul_eq_mul, mul_one] at he
    rwa [← he, one_smul] at hb
  have hrat : q ∈ Set.range (MvPolynomial.map (σ := Fin 2) (algebraMap ℚ K)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro b hb
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.mp hb
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    change σ.toRingEquiv.toRingHom (q.coeff m) = _
    rw [← coeff_map, hfix]
  obtain ⟨G, hG⟩ := hrat
  exact ⟨G, hG.symm ▸ hi', by rw [hG]; exact hr'⟩

#print axioms descendRelation

variable {R Z : Type}
  [Field R] [Algebra AlgebraicNumbers R] [submoduleInProof_4 AlgebraicNumbers R]
  [Field Z] [Algebra AlgebraicNumbers Z] [submoduleInProof_4 AlgebraicNumbers Z]
  [Algebra R Z] [IsScalarTower AlgebraicNumbers R Z]
  [Algebra Z Ω] [IsScalarTower AlgebraicNumbers Z Ω]

open MvPolynomial

/-- The two radical families and rational separating germs to the tower.
The plane relation, its rationality, geometric irreducibility, degree and
all coefficient heights are now conclusions, not inputs. -/
theorem sampledWindow (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
    {I J Γ : Type} [Fintype I] (D : J → Mark AlgebraicNumbers R)
    (v : J → Z) (hg : genusImpl AlgebraicNumbers R = 1) (hv : ∀ j, v j ^ 2 = algebraMap R Z (D j).first)
    (hE : IntermediateField.adjoin R (Set.range v) = ⊤)
    (d : I → J) (hd : Function.Injective (fun i => (D (d i)).q)) (i : I)
    {η : Ω} (hη : η ^ 2 = algebraMap Z Ω (∏ j, (v (d j) - algebraMap AlgebraicNumbers Z (D (d j)).a)))
    (σ : Γ → Ω ≃+* Ω)
    (hX : IntermediateField.adjoin Z (Set.range fun g => σ g η) = ⊤)
    (hlist : ∀ j, ∃ l, (D (d l)).q = (D j).q)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (D (τ j)).q = (D (τ j')).q → (D j).q = (D j').q) ∧
      ∀ j, σ g (algebraMap Z Ω (v j - algebraMap AlgebraicNumbers Z (D j).a)) =
        algebraMap Z Ω (v (τ j) - algebraMap AlgebraicNumbers Z (D (τ j)).a))
    {a : R} {x y : Ω}
    (ha : Transcendental AlgebraicNumbers a) (hrank : finrank AlgebraicNumbers⟮a⟯ R ≤ B)
    (hx : x = algebraMap Z Ω (algebraMap R Z a))
    (hpole : y ∈ pImpl (natDegreeBound AlgebraicNumbers x)⁻)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers)
    (hι : ∀ a : AlgebraicNumbers, ι (algebraMap AlgebraicNumbers Ω a) = HahnSeries.C a)
    {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    (hrows : let n := finrank AlgebraicNumbers⟮x⟯ Ω
      ∀ P : Fin (n^2+1) → valuationSubringInProof AlgebraicNumbers Ω, Function.Injective P →
      (∀ i, (natDegreeBound AlgebraicNumbers x)⁻ (P i) = 0 ∧ (P i).ev x = (i.val:AlgebraicNumbers)) →
      SampleBudget (fun i => (P i).ev y) ((B:ℝ)^88 * L (Real.log H)))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  subst x
  obtain ⟨hg',h₁,h₂⟩ := familyGeometry D v hg hv hE d hd i hη σ hX (by
    intro g
    obtain ⟨τ, hτ, hm⟩ := hσ g
    obtain ⟨e, he⟩ := permOfMarks (fun j => (D j).q) d hd hlist τ hτ
    exact ⟨τ ∘ d, e, fun j => ⟨he j, hm (d j)⟩⟩)
  have htr := transcendentalInProof_54 (inclusion AlgebraicNumbers Z Ω)
    (transcendentalInProof_54 (inclusion AlgebraicNumbers R Z) ha)
  have hb := liftRank (liftRank hrank h₁) h₂
  rw [show B * 4 * 8 = 32 * B by ring] at hb
  obtain ⟨G, hi, hr⟩ := descendRelation htr hpole ι hι hs ht
  exact sampledGerm mit hg' htr hpole hb hgen hi hr ι hs ht hrows hξ hH

#print axioms sampledWindow
end
end Buchi.S4.Window
