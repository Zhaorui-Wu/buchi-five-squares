import ParamPrimitiveCasselsBound

namespace Buchi.S3.Param
open SmallZero

/-- A small integral isotropic vector for a ternary quadratic form.
No symmetry or nonsingularity assumption is required. -/
theorem ternary_small {A : Fin 3 → Fin 3 → ℤ} {H : ℤ} (hA : ∀ i j, |A i j| ≤ H)
    (hex : ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ (∑ i, ∑ j, A i j * x i * x j) = 0) :
    ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ (∑ i, ∑ j, A i j * y i * y j) = 0 ∧
      ∀ i, |y i| ≤ (6*(H+1))^3 := by
  classical
  let P (n : ℕ) := ∃ x : Vec, x ≠ 0 ∧ pair A x x = 0 ∧ ∀ i, |x i| ≤ (n:ℤ)
  have ex : ∃ n, P n := by
    obtain ⟨x,hx,hz⟩ := hex
    refine ⟨Finset.univ.sup (fun i => (x i).natAbs),x,hx,hz,?_⟩
    intro i
    have h := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
  let n := Nat.find ex
  let m := (n:ℤ)
  obtain ⟨x,hx,hz,hb⟩ := show P n from Nat.find_spec ex
  have hm : 0 < m := by
    by_contra! h
    apply hx
    funext i
    exact abs_nonpos_iff.mp ((hb i).trans h)
  have minimal (y : Vec) (hy : y ≠ 0) (he : pair A y y = 0)
      (h : ∀ i, |y i| < m) : False := by
    have h' : P (n-1) := by
      refine ⟨y,hy,he,fun i => ?_⟩
      have := h i
      unfold m at *
      omega
    have : n ≤ n-1 := Nat.find_min' ex h'
    unfold m at hm
    omega
  have hmax : ∃ i, |x i| = m := by
    by_contra! h
    exact minimal x hx hz (fun i => lt_of_le_of_ne (hb i) (h i))
  refine ⟨x,hx,hz,fun i => (hb i).trans ?_⟩
  have hH := (abs_nonneg _).trans (hA 0 0)
  let N := (6*(H+1)).toNat
  have hN : (N:ℤ) = 6*(H+1) := by unfold N; omega
  have hN' : 0 < N := by omega
  have hsq : 27*H < (N:ℤ)^2 := by rw [hN]; nlinarith [sq_nonneg H]
  by_contra! h
  obtain ⟨k,y,hk,hk',he⟩ := approx x hN' hm
  obtain ⟨hy,hy'⟩ := smaller hm hb hmax (by omega : 0 < (N:ℤ)) hk
    (hk'.trans_lt (by rw [hN]; exact h)) he
  by_cases hq : pair A y y = 0
  · exact minimal y hy hq hy'
  exact minimal _ (reflect_ne hx hq) (reflect_zero hz)
    (shrink hA hb hz hm hsq he (by omega))

#print axioms ternary_small
end Buchi.S3.Param
