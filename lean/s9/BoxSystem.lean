import BoxEntries
import BoxNormal
import ContractBounds

open MvPolynomial hiding R
namespace Buchi.S9.Reduction
noncomputable section
variable {ι σ K J : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {a v r : ι → ℕ} {w : σ → ℕ} {P D : ℕ} {I : Ideal (MvPolynomial σ K)}

/-- Data on the shifted equations themselves; no multiplication matrix
    or representation of a determinant coefficient needs to be supplied. -/
structure System (a v r : ι → ℕ) (w : σ → ℕ) (P D : ℕ) (I : Ideal (MvPolynomial σ K)) where
  T : ι → Finset (ι → ℕ)
  F : ι → (ι → ℕ) → Entry σ K
  U : Finset (ι → ℕ)
  A : (ι → ℕ) → Entry σ K
  lower : ∀ i, ∀ b ∈ T i, W v b < v i * a i
  grade : ∀ i, ∀ b ∈ T i, Grade w (F i b) (W v b) (v i * a i)
  initial : ∀ b ∈ U, Grade w (A b) (W v b) D
  low : ∀ i, ∀ b ∈ T i, W r b ≤ P → ∀ k, (F i b).coeff k ∈ I
  base : ∀ b ∈ U, W r b ≤ P → ∀ k, (A b).coeff k ∈ I

namespace System
variable (s : System a v r w P D I)

def normal := Classical.choose (box_normal a v s.T s.F s.lower)

theorem base_eq (x y : Box a) : s.normal (coords x) y = if x=y then 1 else 0 :=
  (Classical.choose_spec (box_normal a v s.T s.F s.lower)).1 x y

theorem rec_eq (i : ι) (e : ι → ℕ) (y : Box a) :
    s.normal (e + Pi.single i (a i)) y =
      ∑ b ∈ s.T i, s.F i b * s.normal (e+b) y :=
  (Classical.choose_spec (box_normal a v s.T s.F s.lower)).2 i e y

def matrix : Matrix (Box a) (Box a) (Entry σ K) := mat s.normal s.U s.A

theorem controls :
    (∀ y ∈ lowRows r a P, ∀ x k, (s.matrix y x).coeff k ∈ I) ∧
    (∀ y x, Grade w (s.matrix y x) (W v (coords y)) (D + W v (coords x))) :=
  matrix_controls s.lower s.base_eq s.rec_eq s.grade s.initial s.low s.base

def Scalar (H : MvPolynomial σ K) (S : Set σ) : Prop :=
  ∃ k Q, ¬ H ∣ s.matrix.det.coeff k ∧ Q ∈ supported K S ∧ H ∣ Q - s.matrix.det.coeff k

end System

open BuchiS8
variable {H : MvPolynomial σ K} {S : Set σ} {c : ℕ}
    {U : J → MvPolynomial σ K} {u : J → ℕ}
    [Fintype σ] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include p

theorem first {f : ι → ℕ}
    (s : System a (fun i => f i * r i) r w (reserve9*P) (44*A*P)
      (Ideal.span (Set.range U)))
    (hH : Prime H) (hc : IsWeightedHomogeneous w H c) (ht : H ∈ supported K S)
    (hu : ∀ i, IsWeightedHomogeneous w (U i) (u i))
    (hσ : Fintype.card σ = 45) (hι : Fintype.card ι = 21) (hcR : c < R)
    (hP : 0 < P) (hv : ∀ i, 0 < r i) (hf : ∀ i, 0 < f i ∧ f i ≤ 22)
    (ha : ∀ i, f i * r i * a i = firstG * P) (h : s.Scalar H S) :
    ∃ n, Witness w S H c U u n ∧ n ≤ 2*R*P := by
  obtain ⟨k,Q,hn,hs,he⟩ := h
  exact contract_box_first p hH hc ht hu hσ hι hcR hP hv hf ha s.matrix
    (fun x => W (fun i => f i * r i) (coords x)) s.controls.1 s.controls.2 k hn hs he

theorem second
    (s : System a r r w P (secondE*P) (Ideal.span (Set.range U)))
    (hH : Prime H) (hc : IsWeightedHomogeneous w H c) (ht : H ∈ supported K S)
    (hu : ∀ i, IsWeightedHomogeneous w (U i) (u i))
    (hσ : Fintype.card σ = 24) (hι : Fintype.card ι = 21) (hcR : c ≤ R*P)
    (hP : 0 < P) (hv : ∀ i, 0 < r i)
    (ha : ∀ i, r i * a i = (secondE+1)*P) (h : s.Scalar H S) :
    ∃ n, Witness w S H c U u n ∧ n < R^23*P := by
  obtain ⟨k,Q,hn,hs,he⟩ := h
  exact contract_box_second p hH hc ht hu hσ hι hcR hP hv ha s.matrix
    (fun x => W r (coords x)) s.controls.1 s.controls.2 k hn hs he

#print axioms first
#print axioms second
end
end Buchi.S9.Reduction
