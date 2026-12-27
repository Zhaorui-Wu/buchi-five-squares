import Contract
import PolyReduction
import SplitHomogeneous
import WeightedDet
import Dehomogenize

/-! The two applications of the §9 low-row argument have different
    division weights and cutoffs, but the contraction is identical.
    Work with the homogenized matrix, before setting the new variable to 1. -/
open MvPolynomial
namespace Buchi.S9
noncomputable section
variable {σ K ι J : Type*} [Field K] [Fintype σ]
    {Q C : MvPolynomial σ K} {U : J → MvPolynomial σ K} {u : J → ℕ}
    {d c ρ : ℕ} {w : σ → ℕ} {S : Set σ}

/-- The output consists of a supported equation AND an explicit bounded
    representation. The degree of a zero multiplier is deliberately irrelevant. -/
def Witness (w : σ → ℕ) (S : Set σ) (C : MvPolynomial σ K) (c : ℕ)
    (U : J → MvPolynomial σ K) (u : J → ℕ) (n : ℕ) : Prop :=
  ∃ (G : MvPolynomial σ K) (T : Finset J) (A : J → MvPolynomial σ K)
    (B : MvPolynomial σ K), ¬ C ∣ G ∧ G ∈ supported K S ∧ IsWeightedHomogeneous w G n ∧
    G = (∑ i ∈ T, A i * U i) + B * C ∧
    (∀ i, IsWeightedHomogeneous w (A i) (n-u i) ∧ (A i ≠ 0 → u i ≤ n)) ∧
    IsWeightedHomogeneous w B (n-c) ∧ (B ≠ 0 → c ≤ n)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include p

theorem contract_power
    (hC : Prime C) (hn : ¬ C ∣ Q)
    (hd : IsWeightedHomogeneous w Q d) (hc : IsWeightedHomogeneous w C c)
    (hs : Q ∈ supported K S) (ht : C ∈ supported K S)
    (hu : ∀ i, IsWeightedHomogeneous w (U i) (u i))
    (hρ : 0 < ρ) (hi : Q ∈ Ideal.span (Set.range U) ^ ρ ⊔ Ideal.span {C}) :
    ∃ n, Witness w S C c U u n ∧ ρ * n ≤ (Fintype.card σ + 2) * d + ρ * c := by
  obtain ⟨b,h⟩ := exists_pow_mem_map_poly (p := p) hi hρ
  have hp : p.Prime := Fact.out
  obtain ⟨M,hM,hmem⟩ := h (b+ρ) (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left hp.two_le _))
  obtain ⟨G,n,hg,hgi,hgs,hgh,hbound⟩ :=
    contractSections p _ M hC hn hd hc hs ht hM hmem
  obtain ⟨T,A,B,hrep,ha,hb⟩ := split_homogeneous hu hc hgh hgi
  exact ⟨n,⟨G,T,A,B,hg,hgs,hgh,hrep,ha,hb⟩,hbound⟩

variable [Fintype ι] [DecidableEq ι] {v a : ι → ℕ} {g r P D : ℕ}

/-- The coefficient is selected after reduction modulo C. The representative
    in the retained variables need not be homogeneous or have a known degree. -/
theorem contract_box
    (hC : Prime C) (hc : IsWeightedHomogeneous w C c) (ht : C ∈ supported K S)
    (hu : ∀ i, IsWeightedHomogeneous w (U i) (u i))
    (hP : 0 < P) (hw : ∀ i, 0 < v i)
    (hlo : ∀ i, r * P < v i * a i) (hhi : ∀ i, v i * a i ≤ g * P)
    (M : Matrix (∀ i, Fin (a i)) (∀ i, Fin (a i)) (Polynomial (MvPolynomial σ K)))
    (wt : (∀ i, Fin (a i)) → ℕ)
    (hm : ∀ i ∈ lowRows v a (r*P), ∀ j k, (M i j).coeff k ∈ Ideal.span (Set.range U))
    (hD : ∀ i j k b, ((M i j).coeff k).coeff b ≠ 0 →
      Finsupp.weight w b + wt i = D + wt j)
    (k : ℕ) (hn : ¬ C ∣ M.det.coeff k)
    (hs : Q ∈ supported K S) (he : C ∣ Q - M.det.coeff k) :
    ∃ n, Witness w S C c U u n ∧ n * r ^ Fintype.card ι ≤
      (Fintype.card σ + 2) * D * (Fintype.card ι).factorial * g ^ Fintype.card ι +
      c * r ^ Fintype.card ι := by
  let ρ := (lowRows v a (r*P)).card
  let d := D * Fintype.card (∀ i, Fin (a i))
  obtain ⟨hm',hd⟩ := weighted_det_coeff M _ wt D w hm hD k
  have hρ : 0 < ρ := lowRows_pos hlo
  have hr := lowRows_ratio hP hw hlo hhi
  let Q' := weightedHomogeneousComponent w d Q
  have hqs : Q' ∈ supported K S := by
    classical
    apply mem_supported.mpr
    intro i hi
    obtain ⟨m,hm,h⟩ := (mem_vars_iff_mem_support i).mp hi
    rw [show Q' = _ from rfl, support_weightedHomogeneousComponent] at hm
    exact mem_supported.mp hs ((mem_vars_iff_mem_support i).mpr ⟨m,(Finset.mem_filter.mp hm).1,h⟩)
  have hdiv : C ∣ Q' - M.det.coeff k := by
    obtain ⟨V,h⟩ := he
    have hh := congrArg (weightedHomogeneousComponent w d) h
    rw [map_sub, hd.weightedHomogeneousComponent_same, mul_comm C, project_mul hc,
      mul_comm _ C] at hh
    exact ⟨_,hh⟩
  have hn' : ¬ C ∣ Q' := fun h => hn ((dvd_sub_right h).mp hdiv)
  have ha : Q' ∈ Ideal.span (Set.range U) ^ ρ ⊔ Ideal.span {C} :=
    Submodule.mem_sup.mpr ⟨_,hm',_,Ideal.mem_span_singleton.mpr hdiv,add_sub_cancel ..⟩
  obtain ⟨n,hout,hb⟩ := contract_power p hC hn'
    (weightedHomogeneousComponent_isWeightedHomogeneous d Q) hc hqs ht hu hρ ha
  refine ⟨n,hout,Nat.le_of_mul_le_mul_left ?_ hρ⟩
  calc
    ρ * (n * r ^ Fintype.card ι) = ρ*n * r ^ Fintype.card ι := by ring
    _ ≤ ((Fintype.card σ + 2) * d + ρ * c) * r ^ Fintype.card ι := Nat.mul_le_mul_right _ hb
    _ = (Fintype.card σ + 2) * D * (Fintype.card (∀ i, Fin (a i)) * r ^ Fintype.card ι) +
      ρ * c * r ^ Fintype.card ι := by unfold d; ring
    _ ≤ (Fintype.card σ + 2) * D * (ρ * (Fintype.card ι).factorial * g ^ Fintype.card ι) +
      ρ * c * r ^ Fintype.card ι := Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _
    _ = _ := by ring

#print axioms contract_power
#print axioms contract_box
end
end Buchi.S9
