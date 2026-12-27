import VerticalDeriv

open Polynomial
namespace Buchi.S9

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The field calculation of §9.3. Take k = K^p, with K the vertical
    coefficient field L of the paper. A generator x with d x = 1
    suffices; neither the dimension nor the kernel is assumed. -/
theorem vertical_field (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]
    (d : Derivation k K K) (x : K) (hx : d x = 1)
    (hxp : ∃ c : k, x^p = algebraMap k K c)
    (hgen : IntermediateField.adjoin k ({x} : Set K) = ⊤)
    (hbase : ∀ c : k, ∃ a : K, a^p = algebraMap k K c) :
    (∀ u : K, d^[p] u = 0) ∧ (∀ u : K, d u = 0 → ∃ a : K, a^p = u) := by
  have hpos := (Fact.out : p.Prime).pos
  obtain ⟨c,hc⟩ := hxp
  have hroot : aeval x (X^p - C c) = 0 := by simp [hc]
  have hint : IsIntegral k x := ⟨_, monic_X_pow_sub_C c hpos.ne', hroot⟩
  let B := PowerBasis.ofAdjoinSimpleEqTop hint hgen
  have he : B.gen = x := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hdim : B.dim ≤ p := by
    have h := B.dim_le_natDegree_of_root (X_pow_sub_C_ne_zero hpos c) (by rwa [he])
    rwa [natDegree_X_pow_sub_C] at h
  have hit : ∀ n : ℕ, ∀ f : k[X],
      d^[n] (aeval x f) = aeval x (derivative^[n] f) := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        d.map_aeval, hx, smul_eq_mul, mul_one]
  constructor
  · intro u
    obtain ⟨f,hf,rfl⟩ := B.exists_eq_aeval u
    rw [he, hit, iterate_derivative_eq_zero (hf.trans_le hdim), map_zero]
  · intro u
    obtain ⟨f,hf,rfl⟩ := B.exists_eq_aeval u
    intro hu
    have hd : f.derivative = 0 := by
      rw [d.map_aeval, he, hx, smul_eq_mul, mul_one] at hu
      by_contra hn
      have hle := B.dim_le_natDegree_of_root hn (by rwa [he])
      exact (lt_irrefl B.dim)
        (hle.trans_lt ((natDegree_derivative_le f).trans_lt ((Nat.sub_le _ _).trans_lt hf)))
    have hz : f.natDegree = 0 := by
      have h := congrArg natDegree (expand_contract p hd hpos.ne')
      rw [natDegree_expand] at h
      have hzero : (contract p f).natDegree = 0 := by
        by_contra hn
        have hle := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hn)
        omega
      rwa [hzero, zero_mul, eq_comm] at h
    rw [eq_C_of_natDegree_eq_zero hz, aeval_C]
    exact hbase _

open IntermediateField

private theorem vertical_adjoin {F : Type*} [Field F] [Algebra F K]
    (M : IntermediateField k K) (y : K) (hy : y ∈ M)
    (hf : ∀ a : F, algebraMap F K a ∈ M) {u : K}
    (hu : u ∈ adjoin F ({y} : Set K)) : u ∈ M := by
  exact adjoin_induction F (motive := fun u _ => u ∈ M)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy) hf
    (fun _ _ _ _ => add_mem) (fun _ _ => inv_mem) (fun _ _ _ _ => mul_mem) hu

/-- If K is separable over K₀(x), with K₀ perfect, then K is generated
    by x over any subfield k containing K^p. No common scalar tower for k
    and K₀ needs to be supplied. -/
theorem vertical_generator (K₀ : Type*) [Field K₀] [Algebra K₀ K]
    (p : ℕ) [Fact p.Prime] [CharP K₀ p] [PerfectRing K₀ p]
    (x : K) [Algebra.IsSeparable (adjoin K₀ ({x} : Set K)) K]
    (hpow : ∀ u : K, ∃ c : k, u^p = algebraMap k K c) :
    adjoin k ({x} : Set K) = ⊤ := by
  let M := adjoin k ({x} : Set K)
  let S := adjoin K₀ ({x} : Set K)
  have hpm : ∀ u : K, u^p ∈ M := by
    intro u
    obtain ⟨c, hc⟩ := hpow u
    rw [hc]
    exact M.algebraMap_mem c
  have hs : ∀ a : S, algebraMap S K a ∈ M := by
    intro a
    change (a : K) ∈ M
    refine vertical_adjoin (F := K₀) M x (mem_adjoin_simple_self k x) ?_ a.property
    intro z
    obtain ⟨b, hb⟩ := surjective_frobenius K₀ p z
    rw [← hb, frobenius_def, map_pow]
    exact hpm _
  apply top_unique
  intro u _
  have hu := mem_adjoin_simple_self S u
  rw [adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable' S K u p] at hu
  exact vertical_adjoin (F := S) M _ (hpm u) hs hu

/-- §9.3 after obtaining the single-variable support witness g. Here
    K₀ is the perfect ground field, K is the paper's L, and the codomain R
    may be the entire polynomial ring in all positive slots. -/
theorem vertical_unit_separable {R : Type*} [CommRing R]
    (K₀ : Type*) [Field K₀] [Algebra K₀ K]
    (p P : ℕ) [Fact p.Prime] [CharP K₀ p] [PerfectRing K₀ p] [CharP K p]
    (x : K) [Algebra.IsSeparable (adjoin K₀ ({x} : Set K)) K]
    (d : Derivation (frobenius K p).fieldRange K K) (hx : d x = 1)
    (τ : K[X] → K[X][X]) (h0 : ∀ f, (τ f).coeff 0 = f)
    (hm : ∀ f g, X^P ∣ τ (f*g) - τ f * τ g)
    (h1 : ∀ f n, ((τ f).coeff 1).coeff n =
        d (f.coeff n) - x^(p-1) * f.derivative.coeff n)
    (g : K[X]) (hg : g ≠ 0) (hd : g.natDegree < P)
    (ι : K[X] →+* R) (I : Ideal R)
    (hi : ∀ j < P, ι ((τ g).coeff j) ∈ I) : I = ⊤ := by
  let k' := (frobenius K p).fieldRange
  have hpow : ∀ u : K, ∃ c : k', u^p = algebraMap k' K c :=
    fun u => ⟨⟨u^p, ⟨u,rfl⟩⟩,rfl⟩
  have hbase : ∀ c : k', ∃ a : K, a^p = algebraMap k' K c := fun c => c.property
  have hgen := vertical_generator K₀ p x hpow
  obtain ⟨hp,hk⟩ := vertical_field p d x hx (hpow x) hgen hbase
  exact vertical_unit p P d x hx hp hk τ h0 hm h1 g hg hd ι I hi

#print axioms vertical_unit_separable
end Buchi.S9
