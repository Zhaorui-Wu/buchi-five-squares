import BranchRoot

/-! A primitive projection generates the geometric function field as well:
the rational expressions in the two coordinates survive a change of model. -/
open IntermediateField MvPolynomial MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Poly" => MvPolynomial (Fin 5) ℚ
variable {E : Type} [Field E] [CharZero E] {a : Fin 5 → E}
  {D : Type} [Field D] [CharZero D] [Algebra AA D] {b : Fin 5 → D}
  {i : Fin 5} {t : ℕ}

theorem project_pair_gen
    (hgen : let K := ℚ⟮a i⟯; K⟮Z t (restrictCoords K a)⟯ = ⊤) (j : Fin 5) :
    a j ∈ ℚ⟮a i, Z t a⟯ := by
  let K := ℚ⟮a i⟯
  let S := adjoin K (Set.range a)
  have hZ : ((Z t (restrictCoords K a) : S) : E) = Z t a := by
    change S.val (Z t (restrictCoords K a)) = _
    simp only [Z,map_sum,map_mul,map_pow,map_natCast]
    rfl
  have h : K⟮Z t a⟯ = S := by
    rw [← hZ, ← lift_adjoin_simple K S _, hgen,lift_top]
  rw [← adjoin_simple_adjoin_simple]
  exact (show a j ∈ K⟮Z t a⟯ from h.symm ▸ subset_adjoin K _ (Set.mem_range_self j))

private theorem pair_range {K : Type} (x y : K) :
    Set.range ![x,y] = {x,y} := by
  ext z
  simp [eq_comm,or_comm]

private theorem pair_eval (p : MvPolynomial (Fin 2) ℚ) :
    aeval a (aeval ![X i,Z t (X : Fin 5 → Poly)] p) = aeval ![a i,Z t a] p := by
  rw [comp_aeval_apply]
  congr 2
  funext j
  fin_cases j <;> simp [Z]

theorem project_pair_transfer
    (he : ∀ F : Poly, aeval a F = 0 ↔ aeval b F = 0)
    (hg : adjoin AA (Set.range b) = ⊤)
    (hgen : let K := ℚ⟮a i⟯; K⟮Z t (restrictCoords K a)⟯ = ⊤) :
    AA⟮b i, Z t b⟯ = ⊤ := by
  have sub : ℚ⟮b i,Z t b⟯ ≤ (AA⟮b i,Z t b⟯).restrictScalars ℚ :=
    adjoin_le_iff.mpr (fun _ hx => subset_adjoin AA _ hx)
  refine top_unique (hg ▸ (show adjoin AA (Set.range b) ≤ AA⟮b i,Z t b⟯ from ?_))
  apply adjoin_le_iff.mpr
  rintro _ ⟨j,rfl⟩
  apply sub
  have h := project_pair_gen hgen j
  rw [← pair_range,mem_adjoin_range_iff] at h
  obtain ⟨p,q,h⟩ := h
  let φ := ![X i, Z t (X : Fin 5 → Poly)]
  have hv (f : MvPolynomial (Fin 2) ℚ) : aeval ![a i,Z t a] f = 0 ↔
      aeval ![b i,Z t b] f = 0 := by
    rw [← pair_eval,← pair_eval]; exact he _
  rw [← pair_range,mem_adjoin_range_iff]
  by_cases hq : aeval ![a i,Z t a] q = 0
  · rw [hq,div_zero] at h
    have hj := (he (X j)).mp (by simpa using h)
    exact ⟨0,0,by simpa using hj⟩
  rw [eq_div_iff hq] at h
  refine ⟨p,q,(eq_div_iff (mt (hv q).mpr hq)).mpr ?_⟩
  have hn := he (X j * aeval φ q - aeval φ p)
  simp only [φ,map_sub,map_mul,aeval_X,pair_eval,sub_eq_zero] at hn
  exact hn.mp h

#print axioms project_pair_transfer
end
end Buchi.S2
