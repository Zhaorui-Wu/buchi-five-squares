import BoxBase

namespace Buchi.S9
namespace BoxReduction
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A strict weight decrease on the tail is unchanged by a monomial
    multiplier. Neither positivity of individual weights nor a term
    order breaking ties is needed. -/
theorem lower (a v : ι → ℕ) (T : ι → Finset (ι → ℕ))
    (h : ∀ i, ∀ b ∈ T i, W v b < v i * a i) (i : ι) (e b : ι → ℕ) (hb : b ∈ T i) :
    W v (e+b) < W v (e + Pi.single i (a i)) := by
  have hadd (d : ι → ℕ) : W v (e+d) = W v e + W v d := by
    simp [W,mul_add,Finset.sum_add_distrib]
  have hs : W v (Pi.single i (a i)) = v i * a i := by
    simp [W, Pi.single_apply, mul_ite]
  rw [hadd,hadd,hs]
  exact Nat.add_lt_add_left (h i b hb) _

omit [Fintype ι] in
/-- With distinct leading coordinates there is a common residual
    exponent after removing both leading pure powers. -/
theorem overlap (a : ι → ℕ) {i j : ι} (hne : i ≠ j) {e f : ι → ℕ}
    (h : e + Pi.single i (a i) = f + Pi.single j (a j)) :
    ∃ c : ι → ℕ, e = c + Pi.single j (a j) ∧ f = c + Pi.single i (a i) := by
  let b : ι → ℕ := Pi.single j (a j)
  have hle : b ≤ e := by
    intro k
    by_cases hk : k = j
    · subst k
      have hh := congrFun h j
      simp [Pi.single_eq_of_ne hne.symm] at hh
      simp [b,hh]
    · simp [b,Pi.single_eq_of_ne hk]
  let c := e - b
  have he : e = c + b := by
    funext k
    exact (Nat.sub_add_cancel (hle k)).symm
  refine ⟨c,he,?_⟩
  rw [he,add_right_comm] at h
  exact (add_right_cancel h).symm

/-- Fix just one reduction at each reducible monomial by well-founded
    recursion. The next lemma upgrades this to every allowed reduction. -/
theorem one_rule (a v : ι → ℕ) (T : ι → Finset (ι → ℕ))
    (F : ι → (ι → ℕ) → R) (h : ∀ i, ∀ b ∈ T i, W v b < v i * a i) :
    ∃ N : (ι → ℕ) → Box a → R,
      (∀ x y : Box a, N (fun j => (x j).val) y = if x = y then 1 else 0) ∧
      ∀ z : ι → ℕ, (∃ (i : ι) (e : ι → ℕ), z = e + Pi.single i (a i)) →
        ∃ (j : ι) (f : ι → ℕ), z = f + Pi.single j (a j) ∧
          ∀ y, N z y = ∑ b ∈ T j, F j b * N (f+b) y := by
  classical
  let red (z : ι → ℕ) := ∃ (i : ι) (e : ι → ℕ), z = e + Pi.single i (a i)
  let step (z : ι → ℕ) (prev : ∀ d : ι → ℕ, W v d < W v z → Box a → R) : Box a → R :=
    if hz : red z then
      let i := hz.choose
      let e := hz.choose_spec.choose
      fun y => ∑ b ∈ (T i).attach, F i b *
        prev (e+b.val) ((lower a v T h i e b.val b.property).trans_eq
          (congrArg (W v) hz.choose_spec.choose_spec.symm)) y
    else fun y => if z = (fun j => (y j).val) then 1 else 0
  let wf := (measure (W v)).wf
  let N := wf.fix (C := fun _ => Box a → R) step
  have he (z : ι → ℕ) : N z = step z (fun d _ => N d) := WellFounded.fix_eq _ _ _
  refine ⟨N,?_,?_⟩
  · intro x y
    have hn : ¬ red (fun j => (x j).val) := by
      rintro ⟨i,e,hi⟩
      have hh := congrFun hi i
      simp only [Pi.add_apply,Pi.single_eq_same] at hh
      have := (x i).isLt
      omega
    have heq : (fun j => (x j).val) = (fun j => (y j).val) ↔ x = y :=
      ⟨fun h => funext fun j => Fin.ext (congrFun h j), fun h => by rw [h]⟩
    rw [he]
    unfold step
    rw [dite_eq_right hn]
    simp only [heq]
  · intro z hz
    change red z at hz
    refine ⟨hz.choose,hz.choose_spec.choose,hz.choose_spec.choose_spec,?_⟩
    intro y
    rw [he z]
    unfold step
    rw [dite_eq_left hz]
    exact Finset.sum_attach _ (fun b => F hz.choose b * N (hz.choose_spec.choose+b) y)

end BoxReduction

/-- Every permitted rewrite has the same output. Distinct indices
    give a diamond by performing both rewrites at lower weight and
    interchanging the two resulting finite sums. -/
theorem box_normal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a v : ι → ℕ) (T : ι → Finset (ι → ℕ)) (F : ι → (ι → ℕ) → R)
    (h : ∀ i, ∀ b ∈ T i, W v b < v i * a i) :
    ∃ N : (ι → ℕ) → Box a → R,
      (∀ x y : Box a, N (fun j => (x j).val) y = if x = y then 1 else 0) ∧
      ∀ (i : ι) (e : ι → ℕ) (y : Box a),
        N (e + Pi.single i (a i)) y = ∑ b ∈ T i, F i b * N (e+b) y := by
  obtain ⟨N,hbox,hr⟩ := BoxReduction.one_rule a v T F h
  refine ⟨N,hbox,?_⟩
  suffices ∀ (z : ι → ℕ) (i : ι) (e : ι → ℕ), z = e + Pi.single i (a i) →
      ∀ y, N z y = ∑ b ∈ T i, F i b * N (e+b) y from
    fun i e => this _ i e rfl
  intro z
  induction z using (measure (W v)).wf.induction with
  | h z ih =>
    intro i e he y
    obtain ⟨j,f,hf,hj⟩ := hr z ⟨i,e,he⟩
    by_cases hij : i = j
    · subst j
      have hef : e = f := add_right_cancel (he.symm.trans hf)
      rw [hef,hj]
    obtain ⟨c,hec,hfc⟩ := BoxReduction.overlap a hij (he.symm.trans hf)
    have hit (k l : ι) (r : ι → ℕ)
        (hz : z = r + Pi.single k (a k)) (hc : r = c + Pi.single l (a l)) :
        (∑ b ∈ T k, F k b * N (r+b) y) =
        ∑ b ∈ T k, ∑ d ∈ T l, F k b * (F l d * N (c+b+d) y) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hlt : W v (r+b) < W v z := by
        rw [hz]
        exact BoxReduction.lower a v T h k r b hb
      have hrb : r+b = c+b+Pi.single l (a l) := by rw [hc,add_right_comm]
      rw [ih (r+b) hlt l (c+b) hrb y, Finset.mul_sum]
    rw [hj,hit j i f hf hfc,hit i j e he hec,Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [add_right_comm c d b,mul_left_comm]

#print axioms box_normal
end Buchi.S9
