import Mathlib
open Polynomial
noncomputable section
namespace Buchi.S2.ProjectionFactor
local notation "P" => MvPolynomial (Fin 2) ℤ
local notation "Ix" => Fin 2 →₀ ℕ

def encode (d : ℕ) (e : Ix) := e 0 + (d+1)*e 1

def univariate (d : ℕ) : P →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℤ ℂ))
    ![Polynomial.X, Polynomial.X ^ (d+1)]

variable {d : ℕ} {J : P}

theorem univariate_sum (d : ℕ) (J : P) :
    univariate d J = ∑ e ∈ J.support, C (J.coeff e:ℂ) * X^(encode d e) := by
  simp only [univariate,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq',
    Fin.prod_univ_two,RingHom.comp_apply,encode,pow_add,pow_mul]
  rfl

theorem exponentBound (h : J.totalDegree ≤ d) {e : Ix} (he : e ∈ J.support) :
    e 0 + e 1 ≤ d := by
  have hm := (MvPolynomial.le_totalDegree he).trans h
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hm

theorem injectiveOnSupport (h : J.totalDegree ≤ d) : Set.InjOn (encode d) J.support := by
  intro e he f hf hc
  have he₀ : e 0 < d+1 := by have := exponentBound h he; omega
  have hf₀ : f 0 < d+1 := by have := exponentBound h hf; omega
  unfold encode at hc
  have hm := congrArg (fun n => n % (d+1)) hc
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he₀,Nat.mod_eq_of_lt hf₀] at hm
  ext i
  fin_cases i
  · exact hm
  · rw [hm] at hc
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel hc)

theorem recoverCoeff (h : J.totalDegree ≤ d) {e : Ix} (he : e ∈ J.support) :
    (univariate d J).coeff (encode d e) = (J.coeff e:ℂ) := by
  rw [univariate_sum,finsetSum_coeff,Finset.sum_eq_single_of_mem e he]
  · simp
  intro f hf hne
  have hne' : encode d f ≠ encode d e := fun hc => hne (injectiveOnSupport h hf he hc)
  simp [Ne.symm hne']

theorem univariate_support (h : J.totalDegree ≤ d) :
    (univariate d J).support = J.support.image (encode d) := by
  ext i
  constructor
  · intro hi
    by_contra hn
    apply Polynomial.mem_support_iff.mp hi
    rw [univariate_sum,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro e he
    have hne : encode d e ≠ i := fun eq => hn (Finset.mem_image.mpr ⟨e,he,eq⟩)
    simp [Ne.symm hne]
  · intro hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    rw [Polynomial.mem_support_iff,recoverCoeff h he]
    exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)

theorem univariate_degree (h : J.totalDegree ≤ d) :
    (univariate d J).natDegree ≤ (d+1)^2 := by
  rw [univariate_sum]
  apply natDegree_sum_le_of_forall_le
  intro e he
  apply (natDegree_C_mul_X_pow_le _ _).trans
  have hb := exponentBound h he
  unfold encode
  nlinarith [Nat.mul_le_mul_left (d+1) (show e 1 ≤ d by omega)]

theorem univariate_l1 (h : J.totalDegree ≤ d) :
    (univariate d J).sum (fun _ a => ‖a‖) = ∑ e ∈ J.support, |(J.coeff e:ℝ)| := by
  rw [Polynomial.sum,univariate_support h,Finset.sum_image (injectiveOnSupport h)]
  apply Finset.sum_congr rfl
  intro e he
  rw [recoverCoeff h he,Complex.norm_intCast]

#print axioms univariate_l1
end Buchi.S2.ProjectionFactor
