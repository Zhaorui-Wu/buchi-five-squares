import ParamIntegerMinor
import ParamJetRow
import TraceFromRRVanishing

/-! Rational descent with primitive integer representatives of small height. -/
open Module Matrix MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
local notation "Q₀" => (⊥ : IntermediateField ℚ AA)
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
  [Algebra Q₀ K] [IsGalois Q₀ K] {n : ℕ} {l : ℝ}

omit [Fintype I] in
/-- A free-coordinate basis is fixed by the Galois group, even when
the individual rows of the matrix need not be fixed. -/
private theorem fixedRational (A : Matrix I J K) (hs : Stable Q₀ A)
    {T : Type} (r : T → J)
    (hin : ∀ y, A.mulVec y = 0 → (∀ t, y (r t) = 0) → y = 0)
    (x : J → K) (hx : A.mulVec x = 0) (hb : ∀ t, x (r t) = 0 ∨ x (r t) = 1)
    (j : J) : ∃ q : ℚ, (q:K) = x j := by
  have : FiniteDimensional Q₀ K := Module.Finite.of_restrictScalars_finite ℚ Q₀ K
  have hg : x j ∈ Set.range (algebraMap Q₀ K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have he : σ ∘ x = x := by
      apply sub_eq_zero.mp
      apply hin
      · rw [mulVec_sub,hs σ _ hx,hx,sub_self]
      · intro t
        rw [Pi.sub_apply,Function.comp_apply]
        rcases hb t with h|h <;> simp [h]
    exact congrFun he j
  obtain ⟨z,hz⟩ := hg
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp z.property
  have he : algebraMap ℚ Q₀ q = z := Subtype.ext hq
  exact ⟨q,by rw [← hz,← he]; simp⟩

omit [Fintype J] in
private theorem independentDiagonal {T : Type} [Fintype T]
    (z : T → J → ℤ) (r : T → J)
    (hn : ∀ t, z t (r t) ≠ 0) (hz : ∀ t s, t ≠ s → z t (r s) = 0) :
    LinearIndependent ℚ (fun t j => (z t j:ℚ)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h t
  have hh := congrFun h (r t)
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hh
  rw [Finset.sum_eq_single t (fun s _ he => by rw [hz s t he,Int.cast_zero,mul_zero])
    (fun he => (he (Finset.mem_univ _)).elim)] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast hn t)

/-- Arbitrarily many rows; the logarithmic coefficient bound depends
on their common row cost H and the number of columns only. -/
theorem primitiveKernel {H : ℝ} (A : Matrix I J K) (hs : Stable Q₀ A)
    (hH : 0 ≤ H)
    (hA : ∀ i, ∃ u : Place K → ℝ, Effective u H ∧ ∀ p j, v p (A i j) ≤ u p)
    (hdim : n ≤ finrank K (solutions A)) :
    ∃ W : Fin n → J → ℤ, LinearIndependent ℚ (fun i j => (W i j:ℚ)) ∧
      (∀ i, A.mulVec (fun j => (W i j:K)) = 0) ∧
      ∀ i j, |(W i j:ℝ)| ≤ Real.exp ((Fintype.card J:ℝ)^2 + Fintype.card J*H) := by
  obtain ⟨r,b,hr,hin⟩ := freeBasis (solutions A)
  let g := Fin.castLE hdim
  let x (t : Fin n) := (b (g t)).val
  have hx (t) : A.mulVec (x t) = 0 := (b (g t)).property
  have hb (t s) : x t (r s) = 0 ∨ x t (r s) = 1 := by
    unfold x
    rw [hr]
    split <;> simp
  have hu (t : Fin n) : ∃ (z : J → ℤ) (d : K), d ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      ∀ j, (z j:K) = d * x t j := by
    choose q hq using fixedRational A hs r hin (x t) (hx t) (hb t)
    have hne : q ≠ 0 := by
      intro he
      have h := hq (r (g t))
      simp [he,x,hr] at h
    obtain ⟨z,d,hd,hz,he⟩ := clearPrimitive hne
    refine ⟨z,(d:K),by exact_mod_cast hd,hz,fun j => ?_⟩
    rw [← hq]
    exact_mod_cast he j
  choose z d hd hz he using hu
  refine ⟨z,independentDiagonal z (fun i => r (g i)) ?_ ?_,?_,?_⟩
  · intro t
    have ht := he t (r (g t))
    simp only [x,hr,↓reduceIte,mul_one] at ht
    exact fun h => hd t (ht.symm.trans (by rw [h,Int.cast_zero]))
  · intro t s h
    have ht := he t (r (g s))
    have hne : g s ≠ g t := by
      intro hh
      apply h
      exact Fin.ext (show (g t).val = (g s).val from congrArg Fin.val hh.symm)
    simp only [x,hr,ite_eq_right hne,mul_zero,Int.cast_eq_zero] at ht
    exact ht
  · intro t
    have ht : (fun j => (z t j:K)) = d t • x t := funext (he t)
    rw [ht,mulVec_smul,hx,smul_zero]
  · intro t j
    exact normalizedPrimitiveBound A hH hA r hin _ (hx t) (hb t) (hz t) (hd t) (he t) j

private theorem primitiveCost (hn : n ≤ B) (hl : 1 ≤ l) :
    (Fintype.card (Col n):ℝ)^2 + Fintype.card (Col n)*(100000*(B:ℝ)^14*l) ≤ (B:ℝ)^18*l := by
  let m := Fintype.card (Col n)
  have hm : m ≤ 6*B^3 := by
    rw [show m = n*(4*B^2+8+1) by simp only [m,Fintype.card_prod,Fintype.card_fin]]
    exact (Nat.mul_le_mul_right _ hn).trans (by decide +kernel)
  have hh : (m:ℝ)^2 + m*(100000*(B:ℝ)^14) ≤ (B:ℝ)^18 := by
    exact_mod_cast (Nat.add_le_add (Nat.pow_le_pow_left hm 2)
      (Nat.mul_le_mul_right (100000*B^14) hm)).trans (by decide +kernel :
        (6*B^3)^2 + (6*B^3)*(100000*B^14) ≤ B^18)
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (zero_le_one.trans hl))
  rw [add_mul,mul_assoc (m:ℝ)]
  exact add_le_add (le_mul_of_one_le_right (sq_nonneg _) hl) le_rfl

theorem integerKernelOfMajorant (b : I → Row K) (hn : n ≤ B) (hl : 1 ≤ l)
    (hc : Closed Q₀ b) (hb : ∀ i, ∃ u : Place K → ℝ, Effective u (100000*(B:ℝ)^14*l) ∧
      ∀ p j, v p (system n (4*B^2+8) (below b) i j) ≤ u p)
    (hd : n+1 ≤ finrank K (solutions (system n (4*B^2+8) (below b)))) :
    ∃ W : Fin (n+1) → Col n → ℤ, LinearIndependent ℚ (fun i j => (W i j : ℚ)) ∧
      (∀ i, (system n (4*B^2+8) (below b)).mulVec (fun j => (W i j : K)) = 0) ∧
      ∀ i j, |(W i j : ℝ)| ≤ Real.exp ((B:ℝ)^18*l) := by
  obtain ⟨W,hi,hw,hc⟩ := primitiveKernel _ (system_stable (below_closed hc))
    (by positivity : 0 ≤ 100000*(B:ℝ)^14*l) hb hd
  exact ⟨W,hi,hw,fun i j => (hc i j).trans (Real.exp_le_exp.mpr (primitiveCost hn hl))⟩

theorem integerKernel (b : I → Row K) (hn : n ≤ B) (hl : 1 ≤ l)
    (hc : Closed Q₀ b) (hb : ∀ i, (b i).Bounded l)
    (hd : n+1 ≤ finrank K (solutions (system n (4*B^2+8) (below b)))) :
    ∃ W : Fin (n+1) → Col n → ℤ, LinearIndependent ℚ (fun i j => (W i j : ℚ)) ∧
      (∀ i, (system n (4*B^2+8) (below b)).mulVec (fun j => (W i j : K)) = 0) ∧
      ∀ i j, |(W i j : ℝ)| ≤ Real.exp ((B:ℝ)^18*l) := by
  refine integerKernelOfMajorant b hn hl hc ?_ hd
  intro i
  obtain ⟨u,hu,h⟩ := system_majorant _ hn hl (below_bounded hb) i
  refine ⟨u,hu.mono ?_,h⟩
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

#print axioms integerKernel
end Buchi.S4.Window.NF.RR
