import Mathlib

open Filter
namespace Buchi.S9
noncomputable section

variable (k D I : Type) [Field k] [Field D] [Algebra k D]

/-- Every finite list of nonzero D-polynomials is simultaneously nonzero
    at some k-point: apply polynomial separation to their product. -/
private theorem generic_filter [Infinite k] :
    ∃ U : Ultrafilter (I → k), ∀ q : MvPolynomial I D, q ≠ 0 →
      ∀ᶠ x in U.toFilter, MvPolynomial.eval (algebraMap k D ∘ x) q ≠ 0 := by
  classical
  let good (q : {q : MvPolynomial I D // q ≠ 0}) : Set (I → k) :=
    {x | MvPolynomial.eval (algebraMap k D ∘ x) q.val ≠ 0}
  suffices h : ∀ S : Finset (Set (I → k)), (↑S : Set (Set (I → k))) ⊆ Set.range good →
      (⋂₀ (↑S : Set (Set (I → k)))).Nonempty by
    obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ h
    exact ⟨U, fun q hq => hU (Set.mem_range_self (f := good) ⟨q,hq⟩)⟩
  intro S hS
  choose q hq using fun s : S => hS s.property
  let Q := ∏ s : S, (q s).val
  have hn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => (q s).property
  have hx : ∃ x : I → k, MvPolynomial.eval (algebraMap k D ∘ x) Q ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap k D))
      (fun _ => Set.infinite_range_of_injective (algebraMap k D).injective)
    intro y hy
    choose x hx using fun i => hy i (Set.mem_univ i)
    rw [show y = algebraMap k D ∘ x from funext fun i => (hx i).symm, h, map_zero]
  obtain ⟨x, hx⟩ := hx
  rw [show Q = ∏ s : S, (q s).val from rfl, map_prod, Finset.prod_ne_zero_iff] at hx
  refine ⟨x, Set.mem_sInter.mpr fun s hs => ?_⟩
  rw [← show good (q ⟨s,hs⟩) = s from hq ⟨s,hs⟩]
  exact hx ⟨s,hs⟩ (Finset.mem_univ _)

variable {A : Type} (U : Ultrafilter A)

private def constHom (R : Type) [Field R] : R →+* Germ U.toFilter R where
  toFun := Germ.const
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def pointwise : Germ U.toFilter k →+* Germ U.toFilter D where
  toFun := Germ.map (algebraMap k D)
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_zero _)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_one _)
  map_add' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun a => map_add (algebraMap k D) (f a) (g a))
  map_mul' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun a => map_mul (algebraMap k D) (f a) (g a))

private def contractDual (ℓ : Module.Dual k D) :
    Germ U.toFilter D →+ Germ U.toFilter k where
  toFun := Germ.map ℓ
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_zero ℓ)
  map_add' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun a => map_add ℓ (f a) (g a))

private theorem contractDual_mul (ℓ : Module.Dual k D) (d : D) (z : Germ U.toFilter k) :
    contractDual k D U ℓ (constHom U D d * pointwise k D U z) = constHom U k (ℓ d) * z := by
  induction z using Germ.inductionOn with
  | _ f =>
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro a
    change ℓ (d * algebraMap k D (f a)) = ℓ d * f a
    rw [mul_comm d, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-! Use the same ultrafilter for k and D. Coordinates are generic over D,
while the pointwise dual detects every possible D-linear dependence. -/

theorem independent_extension [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Infinite K)
      (_ : CharP K p) (_ : PerfectRing K p)
      (L : Type) (_ : Field L) (_ : Algebra D L) (_ : Algebra k L) (_ : Infinite L)
      (_ : IsScalarTower k D L) (ι : K →ₐ[k] L) (N : I → K),
      AlgebraicIndependent D (fun i => ι (N i)) ∧
      ∀ {B : Type} (b : B → K), LinearIndependent k b →
        LinearIndependent D (fun i => ι (b i)) := by
  obtain ⟨U, hU⟩ := generic_filter k D I
  let K := Germ U.toFilter k
  let L := Germ U.toFilter D
  let _ : Algebra k K := (constHom U k).toAlgebra
  let _ : Algebra D L := (constHom U D).toAlgebra
  let _ : Algebra k L := ((constHom U D).comp (algebraMap k D)).toAlgebra
  have : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  have : Infinite L := Infinite.of_injective (algebraMap k L) (algebraMap k L).injective
  have : CharP K p := charP_of_injective_ringHom (constHom U k).injective p
  have : PerfectRing K p := by
    apply PerfectRing.ofSurjective
    intro z
    induction z using Germ.inductionOn with
    | _ f =>
      choose g hg using fun x => IsAlgClosed.exists_pow_nat_eq (f x) (Fact.out : p.Prime).pos
      exact ⟨Germ.ofFun g, Germ.coe_eq.mpr (Eventually.of_forall hg)⟩
  let ι : K →ₐ[k] L := ⟨pointwise k D U, fun _ => rfl⟩
  let N : I → K := fun i => Germ.ofFun (fun x : I → k => x i)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    L, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq (fun _ => rfl), ι, N, ?_, ?_⟩
  · let ev : MvPolynomial I D →+* ((I → k) → D) :=
      RingHom.pi fun x => MvPolynomial.eval (algebraMap k D ∘ x)
    have he : (MvPolynomial.aeval (R := D) (fun i => ι (N i))).toRingHom =
        (Germ.coeRingHom U.toFilter).comp ev := by
      apply MvPolynomial.ringHom_ext
      · intro d
        simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
          RingHom.comp_apply]
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun x => (MvPolynomial.eval_C ..).symm
      · intro i
        simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
          RingHom.comp_apply]
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun x =>
          (MvPolynomial.eval_X (f := algebraMap k D ∘ x) i).symm
    apply algebraicIndependent_iff.mpr
    intro q hq
    by_contra hn
    have hz : (Germ.coeRingHom U.toFilter) (ev q) = 0 :=
      (DFunLike.congr_fun he q).symm.trans hq
    exact ((hU q hn).and (Germ.coe_eq.mp hz)).exists.elim fun _ h => h.1 h.2
  · intro B b hb
    rw [linearIndependent_iff'] at hb ⊢
    intro s c hc i hi
    apply (Module.forall_dual_apply_eq_zero_iff k (c i)).mp
    intro ℓ
    apply hb s (fun j => ℓ (c j)) _ i hi
    have hh := congrArg (contractDual k D U ℓ) hc
    rw [map_sum, map_zero] at hh
    simp only [Algebra.smul_def] at hh ⊢
    change ∑ j ∈ s, contractDual k D U ℓ (constHom U D (c j) * pointwise k D U (b j)) = 0 at hh
    simp only [contractDual_mul] at hh
    exact hh

#print axioms independent_extension
end
end Buchi.S9
