import GenusZeroDegree

/-! A normalized Laurent parameter is unique in its generated field.
Equality of fields turns into degree one in the parameter. Comparing
orders -2, -1, 0 then rules out all non-identity linear fractions. -/

open AlgebraicFunctionFields.V IntermediateField Polynomial
namespace Buchi.S3
noncomputable section

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r s : E}

private theorem generate_inside (L : IntermediateField k E) (y : L) (h : k⟮(y:E)⟯ = L) :
    k⟮y⟯ = ⊤ := by
  apply IntermediateField.map_injective L.val
  rw [adjoin_map, Set.image_singleton]
  change k⟮(y:E)⟯ = _
  rw [h]
  ext t
  constructor
  · exact fun ht => ⟨⟨t,ht⟩,by trivial,rfl⟩
  · rintro ⟨z,_,rfl⟩
    exact z.property

theorem fraction_of_same_adjoin (hr : Transcendental k r) (he : k⟮r⟯ = k⟮s⟯) :
    ∃ a b c d : k, (c ≠ 0 ∨ d ≠ 0) ∧
      s * (algebraMap k E c * r + algebraMap k E d) = algebraMap k E a * r + algebraMap k E b := by
  let L := k⟮r⟯
  let t : L := AdjoinSimple.gen k r
  let u : L := ⟨s,by rw [show L = k⟮s⟯ from he]; exact mem_adjoin_simple_self k s⟩
  have ht : Transcendental k t := fun h => hr (h.algHom L.val)
  have hdeg : Module.finrank k⟮u⟯ L = 1 :=
    finrank_eq_one_iff_eq_top.mpr (generate_inside L u he.symm)
  obtain ⟨p,q,hq,h,hpq,_⟩ := genusZeroDegreeExact ht (generate_inside L t rfl) u
  rw [hdeg] at hpq
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one ((le_max_left _ _).trans_eq hpq)
  obtain ⟨c,d,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one ((le_max_right _ _).trans_eq hpq)
  refine ⟨a,b,c,d,?_,?_⟩
  · by_contra! H
    simp [H.1,H.2] at hq
  · simp only [_root_.map_mul, _root_.map_add, aeval_C, aeval_X] at h
    exact congrArg L.val h

section
open HahnSeries
variable {r s : LaurentSeries k}

private theorem norm_unique {a b c d : k}
    (hr : r.order = -1) (hr₁ : r.coeff (-1) = 1) (hr₀ : r.coeff 0 = 0)
    (hs : s.order = -1) (hs₁ : s.coeff (-1) = 1) (hs₀ : s.coeff 0 = 0)
    (hcd : c ≠ 0 ∨ d ≠ 0)
    (h : s * (single 0 c * r + single 0 d) = single 0 a * r + single 0 b) :
    r = s := by
  have hsr : (s*r).coeff (-2) = 1 := by
    have he := coeff_mul_order_add_order s r
    rw [leadingCoeff_eq, leadingCoeff_eq, hs, hr, hs₁, hr₁, one_mul] at he
    simpa using he
  have hr' : r.coeff (-2) = 0 := coeff_eq_zero_of_lt_order (by rw [hr]; decide)
  have hs' : s.coeff (-2) = 0 := coeff_eq_zero_of_lt_order (by rw [hs]; decide)
  rw [mul_add, mul_left_comm s] at h
  have hc : c = 0 := by
    have H := congrArg (fun f : LaurentSeries k => f.coeff (-2)) h
    simpa only [HahnSeries.coeff_add, coeff_single_zero_mul, coeff_mul_single_zero,
      coeff_single_of_ne (by decide : (-2:ℤ) ≠ 0), hr', hs', hsr,
      mul_zero, zero_mul, mul_one, add_zero] using H
  have hd := hcd.resolve_left (not_not.mpr hc)
  rw [hc, single_eq_zero, zero_mul, zero_add] at h
  have ha : d = a := by
    have H := congrArg (fun f : LaurentSeries k => f.coeff (-1)) h
    simpa only [HahnSeries.coeff_add, coeff_single_zero_mul, coeff_mul_single_zero,
      coeff_single_of_ne (by decide : (-1:ℤ) ≠ 0), hr₁, hs₁,
      mul_one, one_mul, add_zero] using H
  have hb : 0 = b := by
    have H := congrArg (fun f : LaurentSeries k => f.coeff 0) h
    simpa only [HahnSeries.coeff_add, coeff_single_zero_mul, coeff_mul_single_zero, coeff_single_same,
      hr₀, hs₀, mul_zero, zero_mul, zero_add] using H
  rw [← ha, ← hb, single_eq_zero, add_zero, mul_comm s] at h
  exact (mul_left_cancel₀ (single_eq_zero_iff.not.mpr hd) h).symm

theorem param_unique [IsAlgClosed k]
    (hr : r.order = -1) (hr₁ : r.coeff (-1) = 1) (hr₀ : r.coeff 0 = 0)
    (hs : s.order = -1) (hs₁ : s.coeff (-1) = 1) (hs₀ : s.coeff 0 = 0)
    (he : k⟮r⟯ = k⟮s⟯) : r = s := by
  have ht : Transcendental k r := by
    apply transcendentalIffRange.mpr
    rintro ⟨x,rfl⟩
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at hr₁
    rw [coeff_single_of_ne (by decide : (-1:ℤ) ≠ 0)] at hr₁
    exact zero_ne_one hr₁
  obtain ⟨a,b,c,d,hcd,h⟩ := fraction_of_same_adjoin ht he
  simp only [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h
  exact norm_unique (a := a) (b := b) hr hr₁ hr₀ hs hs₁ hs₀ hcd h

#print axioms fraction_of_same_adjoin
#print axioms param_unique
end
end
end Buchi.S3
