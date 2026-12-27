import ProjectBoth
import ProjectLiftThree

open MvPolynomial Buchi.S4.Window Buchi.S5
namespace Buchi.S2
noncomputable section

theorem trans_emb {R S : Type} [CommRing R] [CommRing S] {x : R}
    (ι : R →+* S) (hi : Function.Injective ι)
    (hx : Transcendental ℤ x) : Transcendental ℤ (ι x) := by
  refine transcendental_iff.mpr fun p hp => transcendental_iff.mp hx p (hi ?_)
  change Polynomial.aeval (ι.toIntAlgHom x) p = 0 at hp
  rw [Polynomial.aeval_algHom, AlgHom.comp_apply] at hp
  rw [map_zero]
  exact hp

theorem project_lift {R : Type} [CommRing R] [IsDomain R] {H : ℕ}
    {Y : Roots} (hY : RootBounds Y H) {A : MvPolynomial (Fin 2) ℤ}
    (ε : R →+* ℤ) (u v : R) (hu : ε u = Y 0) (hv : ε v = Y 1)
    (hz : aeval ![u,v] A = 0) (ht : Transcendental ℤ u ∨ Transcendental ℤ v) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (a : Fin 5 → S),
      Lift a (fun j => (Y j:ℤ)) A ∧ (Transcendental ℤ (a 0) ∨ Transcendental ℤ (a 1)) := by
  let y : Fin 5 → ℤ := fun j => Y j
  have hs (i : Fin 5) (_hi : 2 ≤ i.val) : (y i)^2 =
      (1-(i.val:ℤ))*(y 0)^2 + (i.val:ℤ)*(y 1)^2 + (i.val:ℤ)*(i.val-1:ℤ) := by
    unfold y
    rw [hY.formula i]
    unfold S5.S T
    ring
  obtain ⟨S,_,_,ι,δ,a,hin,_,ha,hb,heq,hsq⟩ := project_lift_three ε u v y hu hv hs
  refine ⟨S,inferInstance,inferInstance,a,⟨?_,?_,hsq⟩,?_⟩
  · intro P hp
    have h := comp_aeval_apply a δ.toIntAlgHom P
    rw [hp,map_zero, show (fun j => δ.toIntAlgHom (a j)) = y from funext heq] at h
    exact h.symm
  · rw [ha,hb]
    have h := comp_aeval_apply ![u,v] ι.toIntAlgHom A
    rw [hz,map_zero,show (fun j => ι.toIntAlgHom (![u,v] j)) = ![ι u,ι v] by
      funext j; fin_cases j <;> rfl] at h
    exact h.symm
  · rw [ha,hb]
    exact ht.imp (trans_emb ι hin) (trans_emb ι hin)

#print axioms project_lift
end
end Buchi.S2
