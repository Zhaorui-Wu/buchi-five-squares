import SeedClearHeight

/-! Complete the square and use a single integer multiplier. The
abscissa is unchanged, so its pole and numerator data are preserved. -/
open NumberField Module IntermediateField Buchi.S4.Window MordellPlaneCurves.AbcStatement
namespace Buchi.S4
noncomputable section
variable {E D : Type} [Field E] [NumberField E] [Field D]

theorem seed_clear_mem [Algebra E D] (a b c d e f : E) (x y : D)
    (F : IntermediateField E D) (hx : x ∈ F) (hy : y ∈ F)
    {l : ℝ} (hl : 1 ≤ l) (hE : finrank ℚ E ≤ B) (ha₀ : a ≠ 0)
    (ha : absoluteLogHeight a ≤ (B:ℝ)^54*l) (hb : absoluteLogHeight b ≤ (B:ℝ)^54*l)
    (hc : absoluteLogHeight c ≤ (B:ℝ)^54*l) (hd : absoluteLogHeight d ≤ (B:ℝ)^54*l)
    (he : absoluteLogHeight e ≤ (B:ℝ)^54*l) (hf : absoluteLogHeight f ≤ (B:ℝ)^54*l)
    (heq : y^2 = algebraMap E D a*x^3 + algebraMap E D b*x*y + algebraMap E D c*x^2 +
      algebraMap E D d*y + algebraMap E D e*x + algebraMap E D f) :
    ∃ (A B₀ C D₀ : 𝓞 E) (Z : D), A ≠ 0 ∧
      absoluteLogHeight (A:E) ≤ (B:ℝ)^60*l ∧ absoluteLogHeight (B₀:E) ≤ (B:ℝ)^60*l ∧
      absoluteLogHeight (C:E) ≤ (B:ℝ)^60*l ∧ absoluteLogHeight (D₀:E) ≤ (B:ℝ)^60*l ∧
      Z ∈ F ∧ Z^2 = algebraMap E D (A:E)*x^3 + algebraMap E D (B₀:E)*x^2 +
        algebraMap E D (C:E)*x + algebraMap E D (D₀:E) := by
  obtain ⟨n,hn,hA,hB,hC,hD⟩ := SeedClear.square_entries a b c d e f hl hE ha hb hc hd he hf
  let Z := (n:D) * (2*y - algebraMap E D b*x - algebraMap E D d)
  have hl' := zero_le_one.trans hl
  have height {z : E} (h : SeedClear.Entry z ((B:ℝ)^60*l)) :
      absoluteLogHeight z ≤ (B:ℝ)^60*l :=
    integral_scalar_bound z h.integral (by positivity) h.arch
  refine ⟨⟨_,hA.integral⟩,⟨_,hB.integral⟩,⟨_,hC.integral⟩,⟨_,hD.integral⟩,Z,?_,
    height hA,height hB,height hC,height hD,?_,?_⟩
  · apply RingOfIntegers.coe_ne_zero_iff.mp
    change 4*(n:E)*(n*a) ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn))
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn) ha₀)
  · have h₂ : (2:D) ∈ F := by simp
    exact mul_mem (F.natCast_mem n) (sub_mem (sub_mem (mul_mem h₂ hy)
      (mul_mem (F.algebraMap_mem b) hx)) (F.algebraMap_mem d))
  · change Z^2 = algebraMap E D (4*(n:E)*(n*a))*x^3 +
      algebraMap E D (4*(n:E)*(n*c)+(n*b)*(n*b))*x^2 +
      algebraMap E D (4*(n:E)*(n*e)+2*(n*b)*(n*d))*x +
      algebraMap E D (4*(n:E)*(n*f)+(n*d)*(n*d))
    simp only [Z,map_add,map_mul,map_ofNat,map_natCast]
    linear_combination 4*(n:D)^2*heq

theorem seed_clear (a b c d e f : E) (φ : E →+* D) (x y : D)
    {l : ℝ} (hl : 1 ≤ l) (hE : finrank ℚ E ≤ B) (ha₀ : a ≠ 0)
    (ha : absoluteLogHeight a ≤ (B:ℝ)^54*l) (hb : absoluteLogHeight b ≤ (B:ℝ)^54*l)
    (hc : absoluteLogHeight c ≤ (B:ℝ)^54*l) (hd : absoluteLogHeight d ≤ (B:ℝ)^54*l)
    (he : absoluteLogHeight e ≤ (B:ℝ)^54*l) (hf : absoluteLogHeight f ≤ (B:ℝ)^54*l)
    (heq : y^2 = φ a*x^3 + φ b*x*y + φ c*x^2 + φ d*y + φ e*x + φ f) :
    ∃ (A B₀ C D₀ : 𝓞 E) (Z : D), A ≠ 0 ∧
      absoluteLogHeight (A:E) ≤ (B:ℝ)^60*l ∧ absoluteLogHeight (B₀:E) ≤ (B:ℝ)^60*l ∧
      absoluteLogHeight (C:E) ≤ (B:ℝ)^60*l ∧ absoluteLogHeight (D₀:E) ≤ (B:ℝ)^60*l ∧
      (letI : Algebra E D := φ.toAlgebra; Z ∈ E⟮x,y⟯) ∧
      Z^2 = φ A*x^3 + φ B₀*x^2 + φ C*x + φ D₀ := by
  let _ : Algebra E D := φ.toAlgebra
  exact seed_clear_mem a b c d e f x y E⟮x,y⟯
    (mem_adjoin_pair_left _ _ _) (mem_adjoin_pair_right _ _ _)
    hl hE ha₀ ha hb hc hd he hf heq

#print axioms seed_clear
end
end Buchi.S4
