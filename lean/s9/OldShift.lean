import SelectShift

open Polynomial
namespace Buchi.S9
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

/-- Put the two ordinary coordinates into the two Witt base slots. -/
def oldLift : k[X][X] →+* PairSlots k 21 :=
  MvPolynomial.C.comp (mapRingHom MvPolynomial.C)

/-- A base-only increment of the second vector changes all its Witt slots. -/
def oldYShift : PairSlots k 21 →+* (PairSlots k 21)[X] :=
  wittShift (Slots k 21) 21 p

abbrev incBase (b : Bool) (j : ℕ) : Increments 21 →₀ ℕ :=
  Finsupp.single (b,0) j

theorem oldY_comm (f : PairSlots k 21) :
    joint (pairScale k 21 p) (oldYShift k p f) =
      (pairScale k 21 p f).map (oldYShift k p) :=
  witt_comm (rawScale C 21 p) 21 p f

theorem oldY_eval (G : k[X][X]) :
    oldYShift k p (oldLift k G) = (yShift G).map (oldLift k) := by
  rw [oldYShift,oldLift,RingHom.comp_apply,coe_mapRingHom,shiftBase]
  change (yShift (G.map MvPolynomial.C)).map MvPolynomial.C = _
  ext n
  rw [coeff_map,coeff_map,yShift_coeff,yShift_coeff,hasseDeriv_map]
  rfl

omit [Fact p.Prime] in
theorem oldY_degree : (pairScale k 21 p (oldLift k X)).natDegree ≤ 1 := by
  simp [oldLift,pairScale,rawScale]

theorem oldY_coeff (g : PairSlots k 21) (j : ℕ) :
    (oldYShift k p g).coeff j = (fullShift k p g).coeff (incBase true j) :=
  wittShift_full k p g j

#print axioms oldY_comm
#print axioms oldY_eval
#print axioms oldY_degree
#print axioms oldY_coeff
end
end Buchi.S9
