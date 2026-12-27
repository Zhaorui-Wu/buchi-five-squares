import P.NumberFieldHouses.PlaneModels.Genus

open Polynomial IntermediateField AlgebraicFunctionFields.V
namespace Buchi.S3.Thue

variable {k : Type} [Field k] [IsAlgClosed k] {j : ℕ} {p : k[X]}

theorem kummerIrred (hp : p.Separable) (hdeg : p.natDegree = j) (hj : 4 ≤ j) :
    Irreducible (X^j - C p) := by
  have h0 : j ≠ 0 := by omega
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p
    (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hr := dvd_iff_isRoot.mpr ha
  have hprime : Prime (X - C a) := prime_X_sub_C a
  have hm : (X^j - C p).Monic := monic_X_pow_sub_C _ h0
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime hprime)
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hprime.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [coe_lt_degree, natDegree_X_pow_sub_C] at hn
    rw [coeff_sub, coeff_X_pow, coeff_C, Ideal.mem_span_singleton]
    split_ifs <;> first | omega | simp [hr]
  · rw [← natDegree_pos_iff_degree_pos, natDegree_X_pow_sub_C]
    omega
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow,
      coeff_C_zero]
    simp only [ite_eq_right (Ne.symm h0), zero_sub, dvd_neg, pow_two]
    exact fun h => hprime.not_isUnit (hp.squarefree _ h)
  · exact hm.isPrimitive

theorem kummerRatIrred (hp : p.Separable) (hdeg : p.natDegree = j) (hj : 4 ≤ j) :
    Irreducible (X^j - C (aeval (RatFunc.X : RatFunc k) p)) := by
  have h := kummerIrred hp hdeg hj
  have hpos : (X^j - C p).natDegree ≠ 0 := by rw [natDegree_X_pow_sub_C]; omega
  have hi : Irreducible ((X^j - C p).map (algebraMap k[X] (RatFunc k))) :=
    (h.isPrimitive hpos).irreducible_iff_irreducible_map_fraction_map.mp h
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hi
  rwa [RatFunc.aeval_X_left_eq_algebraMap]

omit [IsAlgClosed k] in
private theorem finiteOverParameter {F E : Type} [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {t : F} {u : E} {f : F} (ht : Transcendental k t) (hg : k⟮t⟯ = ⊤)
    (hj : j ≠ 0) (he : u^j = algebraMap F E f) (hu : F⟮u⟯ = ⊤) :
    submoduleInProof_4 k E := by
  let L := k⟮algebraMap F E t⟯
  have hmap (x : F) : algebraMap F E x ∈ L := by
    have hx : x ∈ k⟮t⟯ := by rw [hg]; trivial
    let σ := IsScalarTower.toAlgHom k F E
    have h : σ x ∈ (k⟮t⟯).map σ := ⟨x, hx, rfl⟩
    rw [adjoin_map, Set.image_singleton] at h
    exact h
  have hi : IsIntegral L u := IsIntegral.of_pow (Nat.pos_of_ne_zero hj) (by
    rw [he]
    exact isIntegral_algebraMap (x := (⟨_, hmap f⟩ : L)))
  have htop : L⟮u⟯ = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ F⟮u⟯ := by rw [hu]; trivial
    refine adjoin_induction F (motive := fun x _ => x ∈ L⟮u⟯) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ rfl
      exact mem_adjoin_simple_self _ _
    · exact fun c => L⟮u⟯.algebraMap_mem (⟨_, hmap c⟩ : L)
    · exact fun _ _ _ _ => add_mem
    · exact fun _ _ => inv_mem
    · exact fun _ _ _ _ => mul_mem
  have hfin := adjoin.finiteDimensional hi
  rw [htop] at hfin
  exact ⟨_, (transcendental_algebraMap_iff (algebraMap F E).injective).mpr ht,
    Module.Finite.of_surjective (topEquiv (F := L) (E := E)).toLinearMap topEquiv.surjective⟩

/-- A simple zero of p forces the full degree of the cyclic cover. Both
fields carry the actual function-field witness used by Project 11. -/
theorem kummerModel (hp : p.Separable) (hdeg : p.natDegree = j) (hj : 4 ≤ j) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : submoduleInProof_4 k F) (t : F)
      (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra F E)
      (_ : IsScalarTower k F E) (_ : submoduleInProof_4 k E) (u : E),
      Transcendental k t ∧ k⟮t⟯ = ⊤ ∧ u^j = algebraMap F E (aeval t p) ∧
      X^j - C (aeval t p) = minpoly F u ∧ F⟮u⟯ = ⊤ := by
  let F := RatFunc k
  let t : F := RatFunc.X
  have ht : Transcendental k t := RatFunc.transcendental_X
  have hg : k⟮t⟯ = ⊤ := RatFunc.adjoin_X
  have hF : submoduleInProof_4 k F := by
    refine ⟨t,ht,?_⟩
    rw [hg]
    exact Module.Finite.of_surjective (Algebra.linearMap (⊤ : IntermediateField k F) F)
      (fun x => ⟨⟨x, by trivial⟩, rfl⟩)
  let q := X^j - C (aeval t p)
  have h0 : j ≠ 0 := by omega
  have hm : q.Monic := monic_X_pow_sub_C _ h0
  have hq : Irreducible q := kummerRatIrred hp hdeg hj
  let : Fact (Irreducible q) := ⟨hq⟩
  let E := AdjoinRoot q
  let u : E := AdjoinRoot.root q
  have hmin : q = minpoly F u := by
    rw [AdjoinRoot.minpoly_root hq.ne_zero, hm.leadingCoeff, inv_one, map_one, mul_one]
  have he : u^j = algebraMap F E (aeval t p) := by
    have h : aeval u (X^j - C (aeval t p)) = 0 :=
      (congrArg (aeval u) hmin).trans (minpoly.aeval F u)
    rw [map_sub, map_pow, aeval_X, aeval_C] at h
    exact sub_eq_zero.mp h
  have hu : F⟮u⟯ = ⊤ := adjoin_root_eq_top q
  exact ⟨F, inferInstance, inferInstance, hF, t, E, inferInstance, inferInstance,
    inferInstance, inferInstance, finiteOverParameter ht hg h0 he hu, u,
    ht, hg, he, hmin, hu⟩

#print axioms kummerModel
end Buchi.S3.Thue
