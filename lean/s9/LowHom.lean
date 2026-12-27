import ChargeExact

open MvPolynomial
namespace Buchi.S9.Iterated
noncomputable section
variable {k : Type} [Field k] {m : ℕ} {p n : ℕ}

/-- Undo dehomogenization within a single graded component. -/
theorem flatten_injective {A B : BoxSlots k m}
    (ha : IsWeightedHomogeneous (hWeight p) A n)
    (hb : IsWeightedHomogeneous (hWeight p) B n)
    (he : flattenPair k m A = flattenPair k m B) : A = B := by
  let L := FractionRing (BoxSlots k m)
  let g := algebraMap (BoxSlots k m) L
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have hx : g (X none) ≠ 0 := mt (map_eq_zero_iff g hg).mp (X_ne_zero _)
  let t := (g (X none))⁻¹
  let φ := eval₂Hom (g.comp C) (fun i => t ^ hWeight p i * g (X i))
  let f := φ.comp (dehomAtOne none).toRingHom
  have hf (b : k) : f (C b) = g (C b) := by simp [f,φ,dehomAtOne]
  have hfx (i : Option (Increments m)) : f (X i) = t ^ hWeight p i * g (X i) := by
    cases i with
    | none => simp [f,φ,dehomAtOne,hWeight,t,inv_mul_cancel₀ hx]
    | some i => simp [f,φ,dehomAtOne]
  have h := congrArg (unpackPair k m) he
  rw [unpack_flatten,unpack_flatten] at h
  have hh : f A = f B := congrArg φ h
  rw [weightedDilation f g t hf hfx ha,weightedDilation f g t hf hfx hb] at hh
  exact hg (mul_left_cancel₀ (pow_ne_zero n (inv_ne_zero hx)) hh)

def pad (n u : ℕ) (A : BoxSlots k m) := A * X none ^ (n-u)

theorem pad_grade {A : BoxSlots k m} {u : ℕ}
    (h : IsWeightedHomogeneous (hWeight p) A u) (hu : u ≤ n) :
    IsWeightedHomogeneous (hWeight p) (pad n u A) n := by
  have he : IsWeightedHomogeneous (hWeight p) (X none : BoxSlots k m) 1 :=
    isWeightedHomogeneous_X k (hWeight p) none
  simpa [pad,smul_eq_mul,Nat.add_sub_of_le hu] using h.mul (he.pow (n-u))

theorem pad_flatten (n u : ℕ) (A : BoxSlots k m) :
    flattenPair k m (pad n u A) = flattenPair k m A := by
  simp [pad,flattenPair]

#print axioms flatten_injective
end
end Buchi.S9.Iterated
