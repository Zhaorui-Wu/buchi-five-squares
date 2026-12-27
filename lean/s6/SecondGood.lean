import SecondTop

open WittVector Polynomial Buchi.S7 Buchi.S6.Lattice
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "R" => MvPolynomial XY k
local notation "W" => WittVector p R
local notation "V" => planeWitt k p 1
local notation "δ" => triScale k p
local notation "B" => (MvPolynomial.X v0 : R)
local notation "C₀" => (MvPolynomial.C : k →+* R)

omit [Fact p.Prime] [CharP k p] in
private theorem top_scaled (v : XY) (d : ℕ) (c : k) :
    δ (C₀ c * B^d * MvPolynomial.X v) = Polynomial.X^(triWeight p v) *
      C (MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single v0 d) c) := by
  have hb : δ B = C B := by
    rw [triScale_X,show triWeight p v0 = 0 by rfl,pow_zero,one_mul]
  rw [map_mul,map_mul,map_pow,hb,triScale_X,triScale_C,← map_pow,← map_mul,
    mul_left_comm,← map_mul,MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.X,MvPolynomial.monomial_mul_monomial,mul_one,add_comm]

private theorem top_square_pos (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j)
    (n : Fin 22) (hn : 0 < n.val) :
    let v : XY := ⟨(1,n.val),n.isLt⟩
    let f := δ ((secondS k p i j (V^2)).coeff n.val)
    f.natDegree ≤ triWeight p v ∧ ∃ c : k, c ≠ 0 ∧
      f.coeff (triWeight p v) = MvPolynomial.monomial
        (Finsupp.single v 1 + Finsupp.single v0 (yWeight p v)) c := by
  intro v f
  obtain ⟨s,hs,he⟩ := tri_slope_base k p hp i j hij
  obtain ⟨z,hz,hf⟩ := second_square_split k p i j n hn s he
  have h₂ : (2 : k) ≠ 0 := by
    have h : ((2 : ℕ) : k) ≠ ((0 : ℕ) : k) := fun h => (by decide : (2:ℕ) ≠ 0)
      (CharP.natCast_injOn_Iio k p (show 2 < p by omega) (show 0 < p by omega) h)
    simpa using h
  have hv : (V).coeff n.val = MvPolynomial.X v :=
    aevalIdentityIdentity (p := p) (dep := depInProof 2 22) (l := 1) n.isLt
  change (δ z).natDegree < triWeight p v at hz
  unfold f
  rw [hf,hv,map_add,top_scaled]
  constructor
  · apply (natDegree_add_le ..).trans
    refine max_le hz.le (natDegree_mul_le.trans ?_)
    rw [natDegree_C,add_zero]
    exact natDegree_X_pow_le _
  · refine ⟨(s*2)^(p^n.val),pow_ne_zero _ (mul_ne_zero hs h₂),?_⟩
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt hz,zero_add,coeff_mul_C,coeff_X_pow,
      ite_eq_left rfl,one_mul]
    rfl

theorem secondSq_good (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) :
    TriGood p (secondChange k p i j (V^2)) (yWeight p) := by
  rintro ⟨⟨b,l⟩,hl⟩ h
  erw [secondChange,chart_eval_X]
  fin_cases b
  · let v : XY := ⟨(0,l),hl⟩
    have hv : (planeWitt k p 0).coeff l = MvPolynomial.X v :=
      aevalIdentityIdentity (p := p) (dep := depInProof 2 22) (l := 0) hl
    change (δ ((planeWitt k p 0).coeff l)).natDegree ≤ 0 ∧
      ∃ c : k, c ≠ 0 ∧ (δ ((planeWitt k p 0).coeff l)).coeff 0 =
        MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single v0 0) c
    rw [hv,triScale_X,show triWeight p v = 0 by rfl,pow_zero,one_mul]
    refine ⟨(natDegree_C ..).le,1,one_ne_zero,?_⟩
    rw [coeff_C_zero,Finsupp.single_zero,add_zero]
    rfl
  · have hn : 0 < l := by
      by_contra! hle
      have : l = 0 := by omega
      subst l
      exact h rfl
    exact top_square_pos k p hp i j hij ⟨l,hl⟩ hn

#print axioms secondSq_good
end
end Buchi.S6
