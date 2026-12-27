import MordellReturnWindow
import BranchDegree
import ProjectionDegree

open AlgebraicFunctionFields.V Module IntermediateField
open MordellPlaneCurves.Arithmetic.PlaneModel MvPolynomial

namespace Buchi.S4.Window
noncomputable section

private theorem eval_int_pair {R S : Type} [CommRing R] [CommRing S] (j : R →+* S)
    (G : MvPolynomial (Fin 2) ℤ) (a b : R) :
    j (G.eval₂ (algebraMap ℤ R) ![a,b]) =
      G.eval₂ (algebraMap ℤ S) ![j a,j b] := by
  rw [eval₂_comp_left, Subsingleton.elim (j.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  congr 1
  funext i
  fin_cases i <;> rfl

def rationalGerm : PowerSeries ℚ →+* LaurentSeries AlgebraicNumbers :=
  (algebraMap (PowerSeries AlgebraicNumbers) (LaurentSeries AlgebraicNumbers)).comp
    (PowerSeries.map (algebraMap ℚ AlgebraicNumbers))

theorem germ_injective : Function.Injective rationalGerm :=
  (IsFractionRing.injective (PowerSeries AlgebraicNumbers) (LaurentSeries AlgebraicNumbers)).comp
    (PowerSeries.map_injective _ (algebraMap ℚ AlgebraicNumbers).injective)

private theorem specialize {A S R : Type} [CommRing A] [CommRing S] [CommRing R]
    {G : MvPolynomial (Fin 2) ℤ} {x y : A}
    (hr : G.eval₂ (algebraMap ℤ A) ![x,y] = 0)
    (ι : A →+* S) (j : R →+* S) (hj : Function.Injective j) (res : R →+* ℚ)
    {s t : R} (hs : ι x = j s) (ht : ι y = j t) :
    eval ![res s, res t] (map (algebraMap ℤ ℚ) G) = 0 := by
  have he : G.eval₂ (algebraMap ℤ R) ![s,t] = 0 := by
    apply hj
    rw [eval_int_pair, ← hs, ← ht, ← eval_int_pair, hr, map_zero, map_zero]
  rw [← eval₂_eq_eval_map, ← eval_int_pair, he, map_zero]

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

/-- The marked formal expansion supplies the physical rational point.
No smoothness assumption on the plane image and no separate point
equation are required. -/
theorem markedPoint {G : MvPolynomial (Fin 2) ℤ} {x y : Ω}
    (hr : aeval ![x,y] (map (algebraMap ℤ AlgebraicNumbers) G) = 0)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t) :
    eval ![s.constantCoeff, t.constantCoeff] (map (algebraMap ℤ ℚ) G) = 0 := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
    Subsingleton.elim ((algebraMap AlgebraicNumbers Ω).comp (algebraMap ℤ AlgebraicNumbers))
      (algebraMap ℤ Ω)] at hr
  exact specialize hr ι rationalGerm germ_injective PowerSeries.constantCoeff hs ht

variable [submoduleInProof_4 AlgebraicNumbers Ω]

/-- Assemble the public certificate from the internal genus and the marked germ.
The plane degree is inferred from the common pole bound via generic projection. -/
theorem germWindow (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
    {G : MvPolynomial (Fin 2) ℤ} {x y : Ω}
    (hg : 2 ≤ genusImpl AlgebraicNumbers Ω)
    (hx : Transcendental AlgebraicNumbers x)
    (hpole : y ∈ pImpl (natDegreeBound AlgebraicNumbers x)⁻)
    (hn : finrank AlgebraicNumbers⟮x⟯ Ω ≤ 32 * B)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (hi : Irreducible (map (algebraMap ℤ AlgebraicNumbers) G))
    (hr : aeval ![x,y] (map (algebraMap ℤ AlgebraicNumbers) G) = 0)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    (hc : coeffLogSup G ≤ (B : ℝ) ^ 93 * L (Real.log H))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  have hp := markedPoint hr ι hs ht
  rw [hξ] at hp
  have hd := integralPlaneDegree hx hi hr hgen hpole
  apply twoRadicalBound mit (hd.le.trans hn) _ hc hp hH
  rw [MvPolynomial.map_map, Subsingleton.elim
    ((algebraMap ℚ AlgebraicNumbers).comp (algebraMap ℤ ℚ)) (algebraMap ℤ AlgebraicNumbers)]
  exact ⟨hi, Ω, inferInstance, inferInstance, x, y, _, hx, hgen, hr, hg, publicGenus⟩

theorem liftRank {X Y : Type} [Field X] [Algebra AlgebraicNumbers X]
    [Field Y] [Algebra AlgebraicNumbers Y] [Algebra X Y] [IsScalarTower AlgebraicNumbers X Y]
    {a : X} {n d : ℕ} (h : finrank AlgebraicNumbers⟮a⟯ X ≤ n)
    (hd : (inclusion AlgebraicNumbers X Y).asIdealEqP ≤ d) :
    finrank AlgebraicNumbers⟮algebraMap X Y a⟯ Y ≤ n * d := by
  let m := inclusion AlgebraicNumbers X Y
  change finrank AlgebraicNumbers⟮m.φ a⟯.toSubfield Y ≤ n * d
  rw [toSubfieldIdentity, finrankIdentity_56]
  exact Nat.mul_le_mul h hd

/-- A generating chain for the remaining independent conjugate products.
The constructors record the equations, not values of the genus. -/
inductive RadicalTail (T : Type) [Field T] [Algebra AlgebraicNumbers T]
    [submoduleInProof_4 AlgebraicNumbers T] (a : T) :
    (Y : Type) → [Field Y] → [Algebra AlgebraicNumbers Y] →
      [submoduleInProof_4 AlgebraicNumbers Y] → Y → ℕ → Prop where
  | base : RadicalTail T a T a 0
  | step {X Y : Type} [Field X] [Algebra AlgebraicNumbers X]
      [submoduleInProof_4 AlgebraicNumbers X] [Field Y] [Algebra AlgebraicNumbers Y]
      [submoduleInProof_4 AlgebraicNumbers Y] [Algebra X Y] [IsScalarTower AlgebraicNumbers X Y]
      {b : X} {n : ℕ} (prev : RadicalTail T a X b n) {f : X} {w : Y}
      (hw : w ^ 2 = algebraMap X Y f)
      (hn : ∀ z : X, z ^ 2 ≠ f) (hgen : X⟮w⟯ = ⊤) :
      RadicalTail T a Y (algebraMap X Y b) (n + 1)

variable {T : Type} [Field T] [Algebra AlgebraicNumbers T] [submoduleInProof_4 AlgebraicNumbers T]

theorem RadicalTail.high {a : T} {b : Ω} {n : ℕ} (tail : RadicalTail T a Ω b n)
    (hg : 2 ≤ genusImpl AlgebraicNumbers T) (ha : Transcendental AlgebraicNumbers a)
    (hr : finrank AlgebraicNumbers⟮a⟯ T ≤ B * 8) :
    2 ≤ genusImpl AlgebraicNumbers Ω ∧ Transcendental AlgebraicNumbers b ∧
    finrank AlgebraicNumbers⟮b⟯ Ω ≤ B * 8 * 2 ^ n := by
  induction tail with
  | base => exact ⟨hg, ha, by simpa using hr⟩
  | step prev hw hn hgen ih =>
    obtain ⟨A⟩ := radicalLayer (k := AlgebraicNumbers) hw hn hgen
    refine ⟨ih.1.trans (genusMonotone A ((by decide : 1 ≤ 2).trans ih.1)),
      transcendentalInProof_54 (inclusion AlgebraicNumbers _ _) ih.2.1, ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact liftRank ih.2.2 A.deg.le

variable {F E : Type}
  [Field F] [Algebra AlgebraicNumbers F] [submoduleInProof_4 AlgebraicNumbers F]
  [Field E] [Algebra AlgebraicNumbers E] [submoduleInProof_4 AlgebraicNumbers E]
  [Algebra F E] [IsScalarTower AlgebraicNumbers F E]
  [Algebra E T] [IsScalarTower AlgebraicNumbers E T]

/-- A variant for a specified chain of independent square roots. In the
conjugate-family case, familyWindow in MordellReturnFamily removes the
remaining length bound and the need to supply such a chain. -/
theorem productWindow (mit : MordellPlaneCurves.Statement) {H ξ : ℕ}
    {I J : Type} [Fintype I] (D : J → Mark AlgebraicNumbers F)
    (d : I → J) (hdist : Function.Injective (fun i => (D (d i)).q)) (v : J → E)
    (hv : ∀ i, v i ^ 2 = algebraMap F E (D i).first)
    (hsplit : IntermediateField.adjoin F (Set.range v) = ⊤) (i : I)
    (hg : genusImpl AlgebraicNumbers F = 1) {u : T}
    (hu : u ^ 2 = algebraMap E T (∏ j, (v (d j) - algebraMap AlgebraicNumbers E (D (d j)).a)))
    (hcover : E⟮u⟯ = ⊤)
    {G : MvPolynomial (Fin 2) ℤ} {x y : Ω}
    {a : F} (ha : Transcendental AlgebraicNumbers a)
    (hra : finrank AlgebraicNumbers⟮a⟯ F ≤ B)
    {n : ℕ} (tail : RadicalTail T (algebraMap E T (algebraMap F E a)) Ω x n)
    (hlen : n ≤ 2)
    (hpole : y ∈ pImpl (natDegreeBound AlgebraicNumbers x)⁻)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (hi : Irreducible (map (algebraMap ℤ AlgebraicNumbers) G))
    (hr : aeval ![x,y] (map (algebraMap ℤ AlgebraicNumbers) G) = 0)
    (ι : Ω →+* LaurentSeries AlgebraicNumbers) {s t : PowerSeries ℚ}
    (hs : ι x = rationalGerm s) (ht : ι y = rationalGerm t)
    (hc : coeffLogSup G ≤ (B : ℝ) ^ 93 * L (Real.log H))
    (hξ : s.constantCoeff = ξ) (hH : H ≤ ξ) : H < tower 216 := by
  obtain ⟨hgE, he⟩ := firstFamily D v hg hv hsplit
  have hfirst := firstRank D v hg hv hsplit (d i)
  obtain ⟨Q, hQ⟩ := productOdd (D ∘ d) hdist (v ∘ d) (fun j => hv (d j)) he i
  obtain ⟨A⟩ := radicalLayer (k := AlgebraicNumbers) hu (oddNonsquare Q hQ) hcover
  have htr := transcendentalInProof_54 (inclusion AlgebraicNumbers E T)
    (transcendentalInProof_54 (inclusion AlgebraicNumbers F E) ha)
  have hrank := liftRank (liftRank hra hfirst) A.deg.le
  rw [mul_assoc] at hrank
  obtain ⟨hg',hx,hn⟩ := tail.high (oddGenus A hgE.ge Q hQ) htr hrank
  have hd' : finrank AlgebraicNumbers⟮x⟯ Ω ≤ 32 * B :=
    hn.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)).trans
      (le_of_eq (by ring)))
  exact germWindow mit hg' hx hpole hd' hgen hi hr ι hs ht hc hξ hH

#print axioms productWindow
end
end Buchi.S4.Window
