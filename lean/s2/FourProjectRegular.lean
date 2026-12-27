import FourPlaneNorm
import FourProjectJetDef

/-! Immersion off the centre of projection.  If the projected velocity
were radial, each signed root would have velocity proportional to its
difference from the last (constant) root. The two quadratic equations
and their first jets then force all four roots equal. -/
open PowerSeries
namespace Buchi.S2.FourKind
noncomputable section
variable {K : Type} [Field K]

private theorem radial_scalar {x y z X Y Z : K}
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hxy : x * Y = y * X) (hyz : y * Z = z * Y) (hzx : z * X = x * Z) :
    ∃ t : K, X = t*x ∧ Y = t*y ∧ Z = t*z := by
  rcases hn with hn|hn|hn
  · refine ⟨X/x,?_,?_,?_⟩
    all_goals field_simp
    all_goals first | linear_combination hxy | linear_combination -hzx
  · refine ⟨Y/y,?_,?_,?_⟩
    all_goals field_simp
    all_goals first | linear_combination -hxy | linear_combination hyz
  · refine ⟨Z/z,?_,?_,?_⟩
    all_goals field_simp
    all_goals first | linear_combination -hyz | linear_combination hzx

private theorem radial_pair {A B u v d : K}
    (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B) (hd : d^2 = 1)
    (he : A*(u^2 - 1) = B*(v^2 - 1))
    (ht : A*u*(u-d) = B*v*(v-d)) : u = d ∧ v = d := by
  have hd' : d ≠ 0 := by rintro rfl; simp at hd
  have h : A*(u-d) = B*(v-d) := by
    apply mul_left_cancel₀ hd'
    linear_combination he - ht - (A-B)*hd
  have h' : A*(u-d)*(u-v) = 0 := by linear_combination ht - v*h
  have hu : u = d := by
    rcases mul_eq_zero.mp h' with h'|h'
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ha)
    have huv := sub_eq_zero.mp h'
    subst v
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (A-B)*(u-d) = 0 by
      linear_combination h)).resolve_left (sub_ne_zero.mpr hab))
  exact ⟨hu,sub_eq_zero.mp ((mul_eq_zero.mp (show B*(v-d) = 0 by
    rw [← h,hu,sub_self,mul_zero])).resolve_left hb)⟩

variable [CharZero K]
private theorem pair_jets {A B : K} {u v : K⟦X⟧} {d t : K}
    (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B) (hd : d^2 = 1)
    (he : C A*(u^2 - 1) = C B*(v^2 - 1))
    (ht : t ≠ 0)
    (hu : coeff 1 u = t*(u.constantCoeff-d))
    (hv : coeff 1 v = t*(v.constantCoeff-d)) :
    u.constantCoeff = d ∧ v.constantCoeff = d := by
  refine radial_pair ha hb hab hd (by simpa using congrArg constantCoeff he) ?_
  have h := congrArg (coeff 1) he
  simp [coeff_one_pow,hu,hv] at h
  apply mul_left_cancel₀ ht
  linear_combination h/2

private theorem projected_tangent {u v w : K⟦X⟧} {A B D : K}
    (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0) (hab : A ≠ B) (had : A ≠ D)
    (hv : C A*(u^2 - 1) = C B*(v^2 - 1))
    (hw : C A*(u^2 - 1) = C D*(w^2 - 1))
    (ht : ¬ (coeff 1 u = 0 ∧ coeff 1 v = 0 ∧ coeff 1 w = 0))
    (d : K) (h1 : d^2 = 1)
    (hne : (v-u).constantCoeff ≠ 0 ∨ (w-u).constantCoeff ≠ 0 ∨
      (C d-u).constantCoeff ≠ 0) :
    FourBranch.NonRadial (v-u) (w-u) (C d-u) := by
  unfold FourBranch.NonRadial
  by_contra! h
  obtain ⟨t,hv',hw',hu'⟩ := radial_scalar hne h.1 h.2.1 h.2.2
  simp only [map_sub,constantCoeff_C,coeff_C,one_ne_zero,ite_false] at hv' hw' hu'
  have hu : coeff 1 u = t*(u.constantCoeff-d) := by linear_combination -hu'
  have hV : coeff 1 v = t*(v.constantCoeff-d) := by linear_combination hv' + hu
  have hW : coeff 1 w = t*(w.constantCoeff-d) := by linear_combination hw' + hu
  have ht' : t ≠ 0 := by
    rintro rfl
    exact ht (by simp [hu,hV,hW])
  obtain ⟨hu₀,hv₀⟩ := pair_jets ha hb hab h1 hv ht' hu hV
  obtain ⟨_,hw₀⟩ := pair_jets ha hd had h1 hw ht' hu hW
  simp [hu₀,hv₀,hw₀] at hne

theorem Lift.nonRadial {r : FourKind} {u v w x y : K⟦X⟧}
    (h : Lift r u v w x y) (ht : coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0)
    (a b c d : Bool)
    (hne : (rootSign b v - rootSign a u).constantCoeff ≠ 0 ∨
      (rootSign c w - rootSign a u).constantCoeff ≠ 0 ∨
      (rootSign d 1 - rootSign a u).constantCoeff ≠ 0) :
    FourBranch.NonRadial (rootSign b v - rootSign a u)
      (rootSign c w - rootSign a u) (rootSign d 1 - rootSign a u) := by
  have hD : rootSign d (1 : K⟦X⟧) = C (rootSign d (1 : K)) := by
    cases d <;> simp [rootSign]
  rw [hD] at hne ⊢
  have hsq (s : Bool) (f : K⟦X⟧) : rootSign s f ^ 2 = f^2 := by
    cases s <;> simp [rootSign]
  have hn : (r.k : K) ≠ 0 ∧ (r.k : K)+r.c ≠ 0 ∧ (r.k : K)+r.e ≠ 0 ∧
      (r.k : K) ≠ r.k+r.c ∧ (r.k : K) ≠ r.k+r.e := by
    cases r <;> norm_num [FourKind.k, FourKind.c, FourKind.e]
  refine projected_tangent hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
    ?_ ?_ ?_ _ (by cases d <;> simp [rootSign]) hne
  · rw [hsq,hsq,map_add,map_natCast,map_natCast]
    linear_combination -h.hx - h.hv
  · rw [hsq,hsq,map_add,map_natCast,map_natCast]
    linear_combination -h.hx - h.hw
  · have hs (s : Bool) (f : K⟦X⟧) : coeff 1 (rootSign s f) = 0 ↔ coeff 1 f = 0 := by
      cases s <;> simp [rootSign]
    simp only [hs]
    rintro ⟨hu,hv,hw⟩
    have hx : coeff 1 x = 0 := by simp [h.hx,coeff_one_pow,hu]
    have hy : coeff 1 y = 0 := by simp [h.hy,coeff_one_mul,hu,hv,hw]
    exact ht.elim (· hx) (· hy)

#print axioms Lift.nonRadial

end
end Buchi.S2.FourKind
