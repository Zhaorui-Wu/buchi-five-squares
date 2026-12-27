import PrimitiveCommon
import PrimitiveRadicals
open MordellPlaneCurves.Arithmetic.PlaneModel
open Module IntermediateField NumberField MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF
local notation "K" => AlgebraicNumbers

theorem rowBudget {c : ℕ} (hc : c ≤ 24 * B) {l : ℝ} (hl : 1 ≤ l) :
    24 * (B:ℝ)^83 * l + ((B:ℝ)^73 * l + c * (5 * ((B:ℝ)^73 * l))) ≤ (B:ℝ)^84 * l := by
  have h : 24 * (B:ℝ)^83 + ((B:ℝ)^73 + c * (5 * (B:ℝ)^73)) ≤ (B:ℝ)^84 := by
    exact_mod_cast (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_right (5 * B^73) hc) (B^73)) (24 * B^83)).trans
      (by decide +kernel : 24 * B^83 + (B^73 + 24 * B * (5 * B^73)) ≤ B^84)
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)

theorem radicalRows {E A J Γ I : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [Fintype A] [Fintype J] [Fintype Γ] [Fintype I] {n : ℕ} (b : Basis A ℚ E)
    (r : Fin (n^2+1) → K) (a : J → K) (x v : J → Fin (n^2+1) → K)
    (u : Γ → Fin (n^2+1) → K)
    (hv : ∀ t j, v j t ^ 2 = a j * x j t)
    (hu : ∀ t g, ∃ d : I → J, Function.Injective d ∧
      u g t ^ 2 = ∏ i, (v (d i) t - a (d i)))
    {l : ℝ} (hl : 1 ≤ l) (hJ : Fintype.card J ≤ 24 * B)
    (hb : ∀ σ : E →+* ℂ, ∀ i, ‖σ (b i)‖ ≤ Real.exp (24 * (B:ℝ)^83 * l))
    (hint : ∀ i, IsIntegral ℤ (b i))
    (hr : ∀ t, scalarBound (r t) ((B:ℝ)^73 * l))
    (ha : ∀ j, scalarBound (a j) ((B:ℝ)^73 * l))
    (hx : ∀ t j, scalarBound (x j t) ((B:ℝ)^73 * l)) :
    CommonVectorHeights (fun (p : Option (J ⊕ Γ) × A × (E →ₐ[ℚ] K)) t =>
      p.2.2 (b p.2.1) * sampleVector (r t) (fun j => v j t) (fun g => u g t) p.1)
      ((B:ℝ)^84 * l) := by
  let basisVec := fun p : A × (E →ₐ[ℚ] K) => p.2 (b p.1)
  let arr := fun t : Fin (n^2+1) =>
    Sum.elim (sampleVector (r t) (fun j => v j t) (fun g => u g t))
      (Sum.elim a (fun j => x j t))
  obtain ⟨L,inst,hL⟩ := commonField (Sum.elim basisVec (Function.uncurry arr))
  let C : A × (E →ₐ[ℚ] K) → L := fun p => ⟨basisVec p,hL (.inl p)⟩
  let R : Fin (n^2+1) → L := fun t => ⟨r t,hL (.inr (t,.inl none))⟩
  let V (t) (j : J) : L := ⟨v j t,hL (.inr (t,.inl (some (.inl j))))⟩
  let U (t) (g : Γ) : L := ⟨u g t,hL (.inr (t,.inl (some (.inr g))))⟩
  let D (t) (j : J) : L := ⟨a j,hL (.inr (t,.inr (.inl j)))⟩
  let X (t) (j : J) : L := ⟨x j t,hL (.inr (t,.inr (.inr j)))⟩
  let S t := sampleVector (R t) (V t) (U t)
  refine ⟨L,inst,fun p t => C p.2 * S t p.1,?_,?_⟩
  · rintro ⟨(_ | (j | g)),p⟩ t <;> rfl
  intro t
  have hv' (j) : V t j ^ 2 = D t j * X t j := by
    apply L.val.injective
    rw [map_pow,map_mul]
    exact hv t j
  have hu' (g) : ∃ d : I → J, Function.Injective d ∧
      U t g ^ 2 = ∏ i, (V t (d i) - D t (d i)) := by
    obtain ⟨d,hd,he⟩ := hu t g
    refine ⟨d,hd,L.val.injective ?_⟩
    rw [map_pow,map_prod]
    simp_rw [map_sub]
    exact he
  have hY : 1 ≤ (B:ℝ)^73 * l := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast (by decide +kernel : 1 ≤ B))) hl
  have hC := conjugateTuple b (by positivity) hb hint C (fun _ => rfl)
  have hS := radicalHeight (R t) (X t) (D t) (V t) (U t) hv' hu' hY
    (hr t L _ rfl) (fun j => hx t j L _ rfl) (fun j => ha j L _ rfl)
  exact (tupleMultiply (S t) C).trans ((add_le_add hC hS).trans (rowBudget hJ hl))

#print axioms radicalRows
end Buchi.S4.Window.NF
