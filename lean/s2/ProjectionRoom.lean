import ProjectionRoomPlane
import ProjectLow

open MvPolynomial Buchi.S4 Buchi.S4.Window Buchi.S5 Buchi.S11.Source06 IntermediateField
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {H : ℕ} {Y : Roots}

/-- The original curve data with a reserve for changing the projection
coordinate. The reserve is retained for every admissible parameter. -/
structure CurveRoom {E : Type} [Field E] [CharZero E] (a : Fin 5 → E)
    (Y : Roots) (H : ℕ) : Prop extends CurveData a Y H where
  planesRoom : ∀ i : Fin 5, (i = 0 ∨ i = 1) → ∀ t, 1 ≤ t → t ≤ U (16*M) →
    ∃ F : Plane, Projected a Y H i t F ∧
      1 + coeffLogSup F + 3*(B:ℝ)^2 ≤ L (Real.log H)

private theorem degree_from_base {A : Plane} (ha : A ≠ 0) (hd : A.totalDegree ≤ 16*M)
    (he : aeval ![a 0,a 1] A = 0)
    (sq : ∀ k : Fin 5, 2 ≤ k.val →
      (a k)^2 = (1-(k.val:E))*(a 0)^2 + (k.val:E)*(a 1)^2 + (k.val:E)*(k.val-1:E))
    (i : Fin 5) (hi : i = 0 ∨ i = 1) (hx : Transcendental ℤ (a i)) :
    let K := ℚ⟮a i⟯
    let D := adjoin K (Set.range a)
    FiniteDimensional K D ∧ Module.finrank K D ≤ 8*(16*M) := by
  have hj : ∃ j : Fin 5, ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧
      baseEquation (a i) (a j) (16*M) := by
    rcases hi with rfl|rfl
    · obtain ⟨q,hn,hq,hv,hc⟩ := projectBaseRelation ha hx he
      exact ⟨1,.inl ⟨rfl,rfl⟩,hx,q,hn,hq.trans hd,hv,hc⟩
    · have hn : rename (Equiv.swap 0 1) A ≠ 0 :=
        fun h => ha ((rename_eq_zero_iff_of_injective _ (Equiv.swap 0 1).injective).mp h)
      obtain ⟨q,hq,hqd,hv,hc⟩ := projectBaseRelation hn hx ((swapA_eval A (a 1) (a 0)).trans he)
      exact ⟨0,.inr ⟨rfl,rfl⟩,hx,q,hq,hqd.trans ((totalDegree_rename_le ..).trans hd),hv,hc⟩
  obtain ⟨j,hij,h⟩ := hj
  exact project_field_degree ℚ⟮a i⟯ a i j hij (subset_adjoin ℚ {a i} rfl)
    (16*M) h.minpoly_le.1 h.minpoly_le.2 sq

theorem large_curve_room (hp : PrimeBudget) (hY : RootBounds Y H) (hH : tower 216 ≤ H) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (a : Fin 5 → E), CurveRoom a Y H := by
  obtain ⟨A,ha,hd,hc,hz⟩ := large_window_curve hp hY hH
  obtain ⟨R,_,_,ε,u,v,hu,hv,he,ht⟩ := projectBaseLift ha hz
  obtain ⟨S,_,_,b,p,hb⟩ := project_lift hY ε u v hu hv he ht
  let : CharZero S := specialize_charZero _ _ p.spec
  obtain ⟨K,_,_,f,hf⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (f : S →+* K),
      Function.Injective f := ⟨FractionRing S,inferInstance,inferInstance,
        algebraMap S (FractionRing S),IsFractionRing.injective _ _⟩
  let y := f ∘ b
  have hsq (k : Fin 5) (hk : 2 ≤ k.val) : (y k)^2 =
      (1-(k.val:K))*(y 0)^2 + (k.val:K)*(y 1)^2 + (k.val:K)*(k.val-1:K) := by
    simpa only [y,Function.comp_apply,map_pow,map_sub,map_mul,map_add,
      map_natCast,map_one] using congrArg f (p.sq k hk)
  have hbase : aeval ![y 0,y 1] A = 0 := by
    have he := comp_aeval_apply ![b 0,b 1] f.toIntAlgHom A
    rw [p.base,map_zero,show (fun j => f.toIntAlgHom (![b 0,b 1] j)) = ![y 0,y 1] by
      funext j; fin_cases j <;> rfl] at he
    exact he.symm
  have planes (i : Fin 5) (hi : i = 0 ∨ i = 1) (t : ℕ) (ht : 1 ≤ t) (hu : t ≤ U (16*M)) :
      ∃ F : Plane, Projected y Y H i t F ∧
        1 + coeffLogSup F + 3*(B:ℝ)^2 ≤ L (Real.log H) := by
    obtain ⟨F,hF,hroom⟩ := projected_room hY p ha hd hc i hi t ht hu
    exact ⟨F,hF.map f,hroom⟩
  refine ⟨K,inferInstance,inferInstance,y,⟨specialize_rational _ _ p.spec K f hf,
    hsq,hb.imp (trans_emb f hf) (trans_emb f hf),degree_from_base ha hd hbase hsq,?_⟩,planes⟩
  intro i hi t ht hu
  obtain ⟨F,hF,_⟩ := planes i hi t ht hu
  exact ⟨F,hF⟩

theorem CurveRoom.primitiveRoom (c : CurveRoom a Y H) (hh : tower 216 ≤ H)
    (mit : MordellPlaneCurves.Statement) (i : Fin 5) (hi : i = 0 ∨ i = 1)
    (hx : Transcendental ℤ (a i)) :
    let K := ℚ⟮a i⟯
    ∃ (t : ℕ) (F : Plane), 1 ≤ t ∧ t ≤ U (16*M) ∧
      K⟮Z t (restrictCoords K a)⟯ = ⊤ ∧ LowPlane a Y H i t F ∧
      1 + coeffLogSup F + 3*(B:ℝ)^2 ≤ L (Real.log H) := by
  obtain ⟨t,_,ht,hu,hg,_⟩ := c.toCurveData.primitive hh mit i hi hx
  obtain ⟨F,hF,hroom⟩ := c.planesRoom i hi t ht hu
  exact ⟨t,F,ht,hu,hg,hF.toLow hh mit,hroom⟩

#print axioms large_curve_room
#print axioms CurveRoom.primitiveRoom
end
end Buchi.S2
