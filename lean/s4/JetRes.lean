import Mathlib

/-! Elimination for U(x,y)/V(x,y) along F(x,y)=0. In A = K[X], X is
the base indeterminate. The outer indeterminate of the resultant is T. -/
open Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section

variable {A : Type} [CommRing A] {n m : ℕ}

def jetRes (F U V : A[X]) (n m : ℕ) : A[X] :=
  resultant (F.map C) (C X * V.map C - U.map C) n m

theorem jetRes_cap (U V : A[X]) (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m) :
    (C X * V.map C - U.map C).natDegree ≤ m :=
  (natDegree_sub_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans hv))
    (natDegree_map_le.trans hu))

theorem jetRes_degree (F U V : A[X]) (n m : ℕ) :
    (jetRes F U V n m).natDegree ≤ n := by
  let M := sylvester (F.map C) (C X * V.map C - U.map C) n m
  let d : Fin (n+m) → ℕ := Fin.addCases (fun _ => 1) (fun _ => 0)
  have h (i j) : (M i j).natDegree ≤ d j := by
    unfold M sylvester d
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · rw [Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]
      split
      · rw [coeff_sub,coeff_C_mul,coeff_map,coeff_map]
        exact (natDegree_sub_le ..).trans (max_le
          ((natDegree_mul_C_le ..).trans natDegree_X_le) (by simp))
      · simp
    · rw [Matrix.of_apply, Fin.addCases_right, Fin.addCases_right]
      split <;> simp [coeff_map]
  change M.det.natDegree ≤ n
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  have hd : (∏ i, M (g i) i).natDegree ≤ n := by
    refine (natDegree_prod_le Finset.univ (fun i => M (g i) i)).trans
      ((Finset.sum_le_sum fun i _ => h (g i) i).trans ?_)
    rw [Fin.sum_univ_add]
    simp [d]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
  · rwa [hg, one_smul]
  · rwa [hg, Units.neg_smul, one_smul, natDegree_neg]

theorem jetRes_eval {D : Type} [CommRing D] (φ : A →+* D) (y z : D)
    (F U V : A[X]) (hn : 0 < n) (hf : F.natDegree ≤ n)
    (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m)
    (hy : F.eval₂ φ y = 0) (hz : V.eval₂ φ y * z = U.eval₂ φ y) :
    (jetRes F U V n m).eval₂ φ z = 0 := by
  let ψ := eval₂RingHom φ z
  obtain ⟨p,q,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant
    (F.map C) (C X * V.map C - U.map C) (natDegree_map_le.trans hf)
    (jetRes_cap U V hu hv) (.inl hn.ne')
  have hc : ψ.comp C = φ := by ext; simp [ψ]
  have hh := congrArg (eval₂RingHom ψ y) h
  simp only [coe_eval₂RingHom,eval₂_add,eval₂_mul,eval₂_sub,eval₂_C,eval₂_map,
    hc,hy,show ψ X = z from eval₂_X ..,← hz,mul_comm z,sub_self,zero_mul,add_zero] at hh
  exact hh.symm

end
end Buchi.S4.Window.NF.RR.JD
