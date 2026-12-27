import P.NumberFieldHouses.PlaneModels.Approx

open AlgebraicFunctionFields.V
open scoped WithZero
noncomputable section
namespace Buchi.S4
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (p : valuationSubringInProof k F)

/-- The subalgebra of rational functions regular at p. -/
def localR : Subalgebra k F where
  carrier := {x | p.1 x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun ha hb => p.1.map_add_le ha hb
  mul_mem' := fun {a b} ha hb => (map_mul p.1 a b).trans_le (mul_le_one' ha hb)
  algebraMap_mem' := fun a => (p.vAddIffValuation _).mp (p.algebraMapEqZero a).ge

theorem mem_localR {x : F} : x ∈ localR p ↔ p.1 x ≤ 1 := Iff.rfl

def piR : localR p :=
  ⟨p.u,(p.vAddIffValuation _).mp (by rw [p.withZeroIdentity.2.1]; decide)⟩

@[simp] theorem coe_piR : (piR p : F) = p.u := rfl

theorem piR_ne_zero : piR p ≠ 0 :=
  fun h => p.withZeroIdentity.2.2 (congrArg Subtype.val h)

theorem localR_div_u {x : F} (h : p.1 x < 1) : x / p.u ∈ localR p := by
  rw [mem_localR,map_div₀,p.withZeroIdentity.1,div_le_one₀ WithZero.exp_pos]
  by_cases hx : x = 0
  · simp [hx]
  rw [p.subtypeIdentity hx,WithZero.exp_le_exp]
  have := (p.valuationIdentityPos hx).mpr h
  omega

variable [IsAlgClosed k] [submoduleInProof_4 k F]

/-- The residue on regular functions is an algebra map. -/
def res : localR p →ₐ[k] k where
  toFun x := p.ev x
  map_one' := p.optionEquivLeftEqAeval (by simp)
  map_zero' := p.optionEquivLeftEqAeval (by simp)
  map_mul' x y := p.searchProcedureMvPolynomial x.property y.property
  map_add' x y := p.addIdentity_16 x.property y.property
  commutes' a := p.optionEquivLeftEqAeval (by simp)

theorem res_apply (x : localR p) : res p x = p.ev x := rfl

@[simp] theorem res_piR : res p (piR p) = 0 := by
  rw [res_apply,coe_piR]
  apply p.optionEquivLeftEqAeval
  rw [map_zero,sub_zero,p.withZeroIdentity.1,← WithZero.exp_zero,WithZero.exp_lt_exp]
  decide

/-- Remove the constant term, leaving a quotient regular at p. -/
theorem localR_step (x : localR p) :
    ∃ y : localR p, x = algebraMap k (localR p) (res p x) + piR p * y := by
  refine ⟨⟨_,localR_div_u p (p.specMapIdentity x.property)⟩,?_⟩
  apply Subtype.ext
  change (x:F) = algebraMap k F (p.ev x) + p.u * (((x:F) - algebraMap k F (p.ev x)) / p.u)
  rw [mul_div_cancel₀ _ p.withZeroIdentity.2.2,add_sub_cancel]

#print axioms res_piR
#print axioms localR_step
end Buchi.S4
