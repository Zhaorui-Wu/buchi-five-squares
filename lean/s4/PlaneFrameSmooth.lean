import PlaneFrame

open MvPolynomial
namespace Buchi.S4
noncomputable section
local notation "Poly" => MvPolynomial (Fin 2) ℤ

theorem planeFrame_eval (t : ℕ) (F : Poly) (x z : ℤ) :
    eval ![x,z+(t:ℤ)*x] (planeFrame t F) = eval ![x,z] F := by
  have he : (fun i : Fin 2 => eval ![x,z+(t:ℤ)*x] (![X 0,X 1 - (t:Poly)*X 0] i)) =
      ![x,z] := by
    funext i
    fin_cases i <;> simp
  rw [planeFrame,hom_bind₁,he]
  have hi : (eval ![x,z+(t:ℤ)*x]).comp (C : ℤ →+* Poly) = RingHom.id ℤ := by
    ext n
    simp
  rw [hi]
  rfl

/-- The first derivative after shearing is the derivative along (1,-t). -/
theorem planeFrame_pderiv (t : ℕ) (F : Poly) :
    pderiv 0 (planeFrame t F) =
      planeFrame t (pderiv 0 F) - (t:Poly)*planeFrame t (pderiv 1 F) := by
  have hx (i : Fin 2) : pderiv 0 (planeFrame t (X i)) =
      planeFrame t (pderiv 0 (X i)) - (t:Poly)*planeFrame t (pderiv 1 (X i)) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · simp [planeFrame,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
    · rw [pderiv_X_of_ne (by decide),pderiv_X_self]
      simp only [planeFrame,bind₁_X_right,Matrix.cons_val_one,Matrix.cons_val_zero,
        map_zero,map_one,map_sub]
      rw [show (t:Poly) = C (t:ℤ) by simp,pderiv_C_mul,pderiv_X_self,
        pderiv_X_of_ne (by decide)]
  unfold planeFrame at hx ⊢
  induction F using MvPolynomial.induction_on with
  | C c => simp [pderiv_C]
  | add P Q hP hQ =>
    simp only [map_add,hP,hQ]
    ring
  | mul_X P i hP =>
    simp only [map_mul,map_add,pderiv_mul,hP,hx]
    ring

theorem planeFrame_smooth (F : Poly) (hf : F ≠ 0) (x z : ℤ)
    (h : eval ![x,z] (pderiv 0 F) ≠ 0 ∨ eval ![x,z] (pderiv 1 F) ≠ 0) :
    ∃ t : ℕ, t ≤ F.totalDegree+1 ∧ eval ![x,z+(t:ℤ)*x] (pderiv 0 (planeFrame t F)) ≠ 0 ∧
      (planeFrame t F).degreeOf 0 = F.totalDegree ∧
      (planeFrame t F).totalDegree = F.totalDegree := by
  let b := eval ![x,z] (pderiv 0 F)
  let c := eval ![x,z] (pderiv 1 F)
  have hb : ∀ i j : ℕ, b = i*c → b = j*c → i = j := by
    intro i j hi hj
    have hn : c ≠ 0 := by
      intro he
      rw [he,mul_zero] at hi
      exact h.elim (fun hb => hb hi) (fun hc => hc he)
    exact_mod_cast mul_right_cancel₀ hn (hi.symm.trans hj)
  obtain ⟨t,ht,hn,hd⟩ := planeFrame_choice F hf (fun t => b = (t:ℤ)*c) hb
  refine ⟨t,ht,?_,hd⟩
  rw [planeFrame_pderiv,map_sub,map_mul,map_natCast,planeFrame_eval,planeFrame_eval]
  exact sub_ne_zero.mpr hn

#print axioms planeFrame_smooth
end
end Buchi.S4
