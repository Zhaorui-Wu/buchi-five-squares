import TriAffineBase

open WittVector Polynomial Buchi.S7
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "R" => MvPolynomial XY k
local notation "W" => WittVector p R
local notation "δ" => triScale k p
local notation "c₀" => (MvPolynomial.C (σ := XY) : k →+* R)

variable [CharP k p]

theorem tri_good_affine (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j)
    (U : W) (hu : FlowDeg δ 0 (truncate 22 U)) :
    TriGood p (chartEval k p (planeWitt k p 0) (pairSlope k p i j *
      (planeWitt k p 1 - U - ((j.val : W)^2 - (i.val : W)^2)))) (fun _ => 0) := by
  intro z hv
  rw [chart_eval_X]
  rcases z with ⟨⟨b,n⟩,hn⟩
  change n < 22 at hn
  fin_cases b
  · let v : XY := ⟨(0,n),hn⟩
    have hx : (planeWitt k p 0).coeff n = MvPolynomial.X v := by
      rw [planeWitt,aevalIdentity,coeff_mk,dite_eq_left hn]
    have ht := tri_fixed k p v
    rw [← hx] at ht
    exact ht
  · have hn' : 0 < n := Nat.pos_of_ne_zero fun h => hv (by subst n; rfl)
    let m : Fin 22 := ⟨n,hn⟩
    let v : XY := ⟨(1,n),hn⟩
    let A := pairSlope k p i j
    let D := (j.val : W)^2 - (i.val : W)^2
    let F := δ ((A * (init n (planeWitt k p 1) - U - D)).coeff n)
    have hF : F.natDegree < triWeight p v := tri_remainder k p i j U hu m hn'
    obtain ⟨c,hc,hc'⟩ := tri_slope_base k p hp i j hij
    have he : δ ((A * (planeWitt k p 1 - U - D)).coeff n) =
        F + X ^ triWeight p v * C (c₀ (c^(p^n)) * MvPolynomial.X v) := by
      have hx : (planeWitt k p 1).coeff n = MvPolynomial.X v := by
        rw [planeWitt,aevalIdentity,coeff_mk,dite_eq_left hn]
      change A.coeff 0 = _ at hc'
      rw [affine_slot A _ U D m,hx,hc',← map_pow,map_add,map_mul,triScale_C,
        triScale_X,map_mul C]
      unfold F
      ac_rfl
    exact tri_affine_top k p v F hF (c^(p^n)) (pow_ne_zero _ hc) _ he

theorem tri_good_first (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) :
    TriGood p (chartEval k p (planeWitt k p 0) (pairS k p i j)) (fun _ => 0) :=
  tri_good_affine k p hp i j hij _ (tri_plane k p)

#print axioms tri_good_first
end
end Buchi.S6
