import SecondFlatten

open MvPolynomial
namespace Buchi.S9
noncomputable section
variable {k : Type} [Field k]

/-- Homogeneous lifts of fixed weight are determined by the z = 1 chart. -/
theorem dehom_second_injective {p d : ℕ} {A B : SecondSlots k}
    (ha : IsWeightedHomogeneous (secondWeight p) A d)
    (hb : IsWeightedHomogeneous (secondWeight p) B d)
    (he : dehomAtOne none A = dehomAtOne none B) : A = B := by
  let L := FractionRing (SecondSlots k)
  let g := algebraMap (SecondSlots k) L
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have hx : g (X none) ≠ 0 := mt (map_eq_zero_iff g hg).mp (X_ne_zero _)
  let t := (g (X none))⁻¹
  let φ := eval₂Hom (g.comp C) (fun i => t ^ secondWeight p i * g (X i))
  let f := φ.comp (dehomAtOne none).toRingHom
  have hf (b : k) : f (C b) = g (C b) := by simp [f,φ,dehomAtOne]
  have hfx (i : SecondIdx) : f (X i) = t ^ secondWeight p i * g (X i) := by
    cases i with
    | none => simp [f,φ,dehomAtOne,secondWeight,t,inv_mul_cancel₀ hx]
    | some i => simp [f,φ,dehomAtOne]
  have hh : f A = f B := congrArg φ he
  rw [weightedDilation f g t hf hfx ha,weightedDilation f g t hf hfx hb] at hh
  exact hg (mul_left_cancel₀ (pow_ne_zero d (inv_ne_zero hx)) hh)

/-- Killing the positive coordinates commutes with dehomogenization.
    Since the affine equation is free of them, so is its homogeneous lift. -/
theorem second_supported (p : ℕ) (F : Polynomial (Polynomial k))
    (H : SecondSlots k) (d : ℕ) (h : IsWeightedHomogeneous (secondWeight p) H d)
    (he : flattenSecond k H = F.map C) : H ∈ supported k secondRetained := by
  let ι : secondRetained → SecondIdx := Subtype.val
  have hi : Function.Injective ι := Subtype.val_injective
  let π : SecondSlots k →ₐ[k] SecondSlots k := (rename ι).comp (killCompl hi)
  have hx (i : SecondIdx) (hi' : i ∈ secondRetained) : π (X i) = X i := by
    let j : secondRetained := ⟨i,hi'⟩
    have hu : rename ι (X j : MvPolynomial secondRetained k) = X i := rename_X ι j
    rw [← hu, show π = _ from rfl, AlgHom.comp_apply, killCompl_rename_app]
  have hz (i : Fin 21) : π (X (some (some (some i)))) = 0 := by
    have hn : some (some (some i)) ∉ Set.range ι := by
      rintro ⟨j,hj⟩
      exact j.property i hj
    simp [π, killCompl, hn]
  let ψ := Polynomial.mapRingHom (C.comp (constantCoeff : Slots k 21 →+* Polynomial k))
    (S := Slots k 21)
  have hp : (flattenSecond k).comp π.toRingHom = ψ.comp (flattenSecond k) := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro z
      simp [flattenSecond,ψ,algHom_C]
    · rintro (_|(_|(_|i)))
      · simp [hx none (by simp [secondRetained]),flattenSecond,ψ]
      · simp [hx (some none) (by simp [secondRetained]),flattenSecond,ψ]
      · simp [hx (some (some none)) (by simp [secondRetained]),flattenSecond,ψ]
      · simp [hz,flattenSecond,ψ]
  have hpH : IsWeightedHomogeneous (secondWeight p) (π H) d := by
    intro e hne
    exact h (mem_support_iff.mp (support_rename_killCompl_subset hi (mem_support_iff.mpr hne)))
  have hs : flattenSecond k (π H) = flattenSecond k H := by
    change ((flattenSecond k).comp π.toRingHom) H = _
    rw [hp, RingHom.comp_apply, he]
    simp [ψ, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro z
    simp
  have hh := congrArg (unpackSecond k) hs
  rw [unpack_flatten_second, unpack_flatten_second] at hh
  rw [supported_eq_range_rename]
  exact ⟨killCompl hi H, dehom_second_injective hpH h hh⟩

#print axioms second_supported

end
end Buchi.S9
