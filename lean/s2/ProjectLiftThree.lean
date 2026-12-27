import ProjectLiftSquare

namespace Buchi.S2

/-- Lift the three missing marks along one tower of domains. All roots
    specialize to the prescribed integers, preserving their signs. -/
theorem project_lift_three {R : Type} [CommRing R] [IsDomain R]
    (ε : R →+* ℤ) (u v : R) (Y : Fin 5 → ℤ) (hu : ε u = Y 0) (hv : ε v = Y 1)
    (hy : ∀ i : Fin 5, 2 ≤ i.val →
      (Y i)^2 = (1-(i.val:ℤ))*(Y 0)^2 + (i.val:ℤ)*(Y 1)^2 + (i.val:ℤ)*(i.val-1:ℤ)) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S)
      (ι : R →+* S) (δ : S →+* ℤ) (a : Fin 5 → S),
      Function.Injective ι ∧ δ.comp ι = ε ∧ a 0 = ι u ∧ a 1 = ι v ∧
      (∀ i, δ (a i) = Y i) ∧ (∀ i : Fin 5, 2 ≤ i.val →
        (a i)^2 = (1-(i.val:S))*(a 0)^2 + (i.val:S)*(a 1)^2 + (i.val:S)*(i.val-1:S)) := by
  let r (i : Fin 5) : R := (1-(i.val:R))*u^2 + (i.val:R)*v^2 + (i.val:R)*(i.val-1:R)
  have hr (i : Fin 5) (hi : 2 ≤ i.val) : ε (r i) = (Y i)^2 := by
    simp only [r,map_add,map_mul,map_sub,map_natCast,map_one,map_pow,hu,hv,hy i hi]
  obtain ⟨A,_,_,f,α,x,hf,hα,hx,hx₂,_⟩ := project_lift_square (r 2) ε (Y 2) (hr 2 (by decide))
  have hα' (z : R) : α (f z) = ε z := DFunLike.congr_fun hα z
  obtain ⟨B,_,_,g,β,y,hg,hβ,hy',hy₂,_⟩ :=
    project_lift_square (f (r 3)) α (Y 3) (by rw [hα']; exact hr 3 (by decide))
  have hβ' (z : A) : β (g z) = α z := DFunLike.congr_fun hβ z
  obtain ⟨S,cr,dom,k,δ,w,hk,hδ,hw,hw₂,_⟩ :=
    project_lift_square (g (f (r 4))) β (Y 4) (by rw [hβ',hα']; exact hr 4 (by decide))
  have hδ' (z : B) : δ (k z) = β z := DFunLike.congr_fun hδ z
  let ι := k.comp (g.comp f)
  let a : Fin 5 → S := ![ι u, ι v, k (g x), k y, w]
  have hιε (z : R) : δ (ι z) = ε z := by
    simp only [ι,RingHom.comp_apply,hδ',hβ',hα']
  refine ⟨S,cr,dom,ι,δ,a,hk.comp (hg.comp hf),RingHom.ext hιε,rfl,rfl,?_,?_⟩
  · intro i
    fin_cases i
    · exact (hιε u).trans hu
    · exact (hιε v).trans hv
    · exact (hδ' (g x)).trans ((hβ' x).trans hx)
    · exact (hδ' y).trans hy'
    · exact hw
  · intro i hi
    have hs : a i ^ 2 = ι (r i) := by
      fin_cases i
      · exact False.elim ((by decide : ¬ 2 ≤ (0 : Fin 5).val) hi)
      · exact False.elim ((by decide : ¬ 2 ≤ (1 : Fin 5).val) hi)
      · change (k (g x))^2 = k (g (f (r 2)))
        rw [← map_pow,← map_pow,hx₂]
      · change (k y)^2 = k (g (f (r 3)))
        rw [← map_pow,hy₂]
      · exact hw₂
    rw [hs]
    simp only [r,map_add,map_mul,map_sub,map_natCast,map_one,map_pow]
    rfl

#print axioms project_lift_three
end Buchi.S2
