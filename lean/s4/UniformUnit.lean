import Mathlib

open PowerSeries
namespace Buchi.S4

/-- Extract a positive integral root of a unit by reverting the power map
in the local coordinate centered at a root of its constant term. -/
theorem uniformUnit {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (f : PowerSeries k) (h : f.constantCoeff ≠ 0) (e : ℕ) (he : 0 < e) :
    ∃ g : PowerSeries k, g.constantCoeff ≠ 0 ∧ g ^ e = f := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq f.constantCoeff he
  have ha0 : a ≠ 0 := fun h0 => h (ha.symm.trans (by rw [h0,zero_pow he.ne']))
  let P : PowerSeries k := (X + C a) ^ e - C f.constantCoeff
  have hP : P.constantCoeff = 0 := by simp [P,ha]
  have hp : IsUnit (P.coeff 1) := by
    have he0 : (e : k) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
    simp [P,coeff_one_pow,isUnit_iff_ne_zero,he0,ha0]
  let y := f - C f.constantCoeff
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' (by simp [y])
  let Q := P.substInvOfIsUnit hp
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit P hp
  have hroot : (Q + C a) ^ e - C f.constantCoeff = X := by
    have hrev : P.subst Q = X := P.subst_substInvOfIsUnit_right hP hp
    unfold P at hrev
    rw [subst_sub hQ,subst_pow hQ,subst_add hQ,subst_X hQ,subst_C,subst_C] at hrev
    exact hrev
  let σ : PowerSeries k →ₐ[k] PowerSeries k := substAlgHom hy
  have hC (z : k) : σ (C z) = C z := σ.commutes z
  have hx : σ X = y := substAlgHom_X hy
  have hg := congrArg σ hroot
  rw [map_sub,map_pow,map_add,hC,hC,hx] at hg
  have hg' : (σ Q + C a) ^ e = f := sub_left_inj.mp hg
  refine ⟨_,?_,hg'⟩
  intro h0
  apply h
  rw [← hg',map_pow,h0,zero_pow he.ne']

#print axioms uniformUnit
end Buchi.S4
