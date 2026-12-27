import InverseBase

open Polynomial
open scoped Pointwise
namespace Buchi.S7
noncomputable section

variable {S : Type} [CommRing S] {p : ℕ} {σ : S →+* S[X]}
    {i j a b : Index} {f g : MvPolynomial Slot S}

private theorem entry (hf : Normal p σ i f) (ha : a ∈ f.support) :
    charge p i ≤ charge p a ∧ q p i ≤ q p a ∧ (a = i ∨ q p i < q p a) ∧
      (σ (f.coeff a)).natDegree ≤ 1010 * (q p a - q p i) := by
  by_cases h : a = i
  · subst a
    simp [hf.diag]
  obtain ⟨hc,hq,hd⟩ := hf.off a ha h
  exact ⟨hc,hq.le,.inr hq,hd⟩

private theorem pair_entry (hf : Normal p σ i f) (hg : Normal p σ j g)
    (ha : a ∈ f.support) (hb : b ∈ g.support) :
    charge p (i+j) ≤ charge p (a+b) ∧
      ((a,b) = (i,j) ∨ q p (i+j) < q p (a+b)) ∧
      (σ (f.coeff a * g.coeff b)).natDegree ≤ 1010 * (q p (a+b) - q p (i+j)) := by
  obtain ⟨ca,qa,ea,da⟩ := entry hf ha
  obtain ⟨cb,qb,eb,db⟩ := entry hg hb
  simp only [map_add, map_mul]
  refine ⟨Nat.add_le_add ca cb,?_,natDegree_mul_le.trans ?_⟩
  · rcases ea with rfl | h
    · rcases eb with rfl | h
      · exact .inl rfl
      · exact .inr (by omega)
    · exact .inr (by omega)
  · omega

/-- Convolution has exactly one possible contribution on the diagonal;
    all other contributions pay the sum of the two weight gaps. -/
theorem Normal.mul (hf : Normal p σ i f) (hg : Normal p σ j g) :
    Normal p σ (i+j) (f*g) := by
  classical
  constructor
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single_of_mem (i,j)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
    · simp [hf.diag,hg.diag]
    rintro ⟨a,b⟩ hab hne
    by_cases ha : a ∈ f.support
    · by_cases hb : b ∈ g.support
      · have hq := (pair_entry hf hg ha hb).2.1.resolve_left hne
        have he : a+b = i+j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [he] at hq
        exact (lt_irrefl _ hq).elim
      · simp [MvPolynomial.notMem_support_iff.mp hb]
    · simp [MvPolynomial.notMem_support_iff.mp ha]
  · intro k hk hne
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hk)
    obtain ⟨hc,hq,_⟩ := pair_entry hf hg ha hb
    refine ⟨hc,hq.resolve_left (fun h => hne (congrArg (fun z : Index × Index =>
      z.1 + z.2) h)),?_⟩
    rw [MvPolynomial.coeff_mul,map_sum]
    apply natDegree_sum_le_of_forall_le
    rintro ⟨u,v⟩ huv
    by_cases hu : u ∈ f.support
    · by_cases hv : v ∈ g.support
      · have he : u+v = a+b := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        rw [← he]
        exact (pair_entry hf hg hu hv).2.2
      · simp [MvPolynomial.notMem_support_iff.mp hv]
    · simp [MvPolynomial.notMem_support_iff.mp hu]

private theorem normal_one : Normal p σ 0 (1 : MvPolynomial Slot S) := by
  constructor
  · simp
  · intro j hj hj0
    exact (MvPolynomial.mem_support_iff.mp hj (by
      rw [MvPolynomial.coeff_one,ite_eq_right (Ne.symm hj0)])).elim

private theorem normal_pow {x : Slot} (hf : Normal p σ (Finsupp.single x 1) f) (n : ℕ) :
    Normal p σ (Finsupp.single x n) (f^n) := by
  induction n with
  | zero => simpa using (normal_one (p := p) (σ := σ))
  | succ n ih =>
    rw [pow_succ, Finsupp.single_add]
    exact ih.mul hf

theorem normal_product {ψ : Slot → MvPolynomial Slot S}
    (h : ∀ i, Normal p σ (Finsupp.single i 1) (ψ i)) (a : Index) :
    Normal p σ a (∏ i, (ψ i) ^ (a i)) := by
  classical
  have aux' (t : Finset Slot) :
      Normal p σ (∑ i ∈ t, Finsupp.single i (a i)) (∏ i ∈ t, (ψ i) ^ (a i)) := by
    induction t using Finset.induction_on with
    | empty => simpa using (normal_one (p := p) (σ := σ))
    | @insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      exact (normal_pow (h x) (a x)).mul ih
  have he : (∑ i, Finsupp.single i (a i)) = a := by
    ext x
    simp
  simpa only [he] using aux' Finset.univ

#print axioms normal_product
end
end Buchi.S7
