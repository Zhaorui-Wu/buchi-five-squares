import ProjectLifting
import ProjectBaseLift
import RadicalV

open MvPolynomial Buchi.S4 Buchi.S4.Window Buchi.S5 Buchi.S11.Source06
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "Plane" => MvPolynomial (Fin 2) ℤ

/-- The parameter remains free so that poles and embeddings can be separated later. -/
structure Projected {R : Type} [CommRing R] (a : Fin 5 → R) (Y : Roots)
    (H : ℕ) (i : Fin 5) (t : ℕ) (F : Plane) : Prop where
  irr : Irreducible F
  generic : aeval ![a i,Z t a] F = 0
  actual : eval ![(Y i:ℤ),Z t (fun j => (Y j:ℤ))] F = 0
  positive : 0 < F.totalDegree
  degree : F.totalDegree ≤ B
  height : 1 + coeffLogSup F ≤ L (Real.log H)
  dominates : (H : ℤ) ≤ Z t (fun j => (Y j:ℤ))

theorem large_projection (hp : PrimeBudget) {Y : Roots} {H : ℕ}
    (hY : RootBounds Y H) (hH : tower 216 ≤ H) :
    ∃ (A : Plane) (R : Type) (_ : CommRing R) (_ : IsDomain R) (a : Fin 5 → R),
      A ≠ 0 ∧ A.totalDegree ≤ 16*M ∧ Lift a (fun j => (Y j:ℤ)) A ∧
      (Transcendental ℤ (a 0) ∨ Transcendental ℤ (a 1)) ∧
      ∀ (i : Fin 5), (i = 0 ∨ i = 1) → ∀ t, 1 ≤ t → t ≤ U (16*M) →
        ∃ F : Plane, Projected a Y H i t F := by
  obtain ⟨A,ha,hd,hm,he⟩ := large_window_curve hp hY hH
  obtain ⟨R,_,_,ε,u,v,hu,hv,hz,ht⟩ := projectBaseLift ha he
  obtain ⟨S,_,_,a,p,hr⟩ := project_lift hY ε u v hu hv hz ht
  refine ⟨A,S,inferInstance,inferInstance,a,ha,hd,p,hr,?_⟩
  intro i hi t ht hu
  obtain ⟨F,hf,hg,he',hd',hdF,hl⟩ := project_both p i hi H t
    (betaH_nonneg (le_trans (by decide : 1 ≤ 100) hY.large)) ha hd hm (Radical.V_mass ht hu)
  refine ⟨F,hf,hg,he',hd',hdF,hl,physical ht _ (fun j => Int.natCast_nonneg _) ?_⟩
  exact ⟨4,le_of_eq (congrArg Int.ofNat hY.last.symm)⟩

#print axioms large_projection
end
end Buchi.S2
