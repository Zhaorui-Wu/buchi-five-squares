import GeometricWindow

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice

def GeometricCase (g : ℕ) : Prop :=
  ∃ (Y : Roots) (H : ℕ) (i : Fin 5) (t : ℕ) (P : Plane)
      (D : Type) (_ : Field D) (_ : Algebra AA D) (_ : submoduleInProof_4 AA D) (u v : D),
    WindowModel Y H i t P u v ∧ genusImpl AA D = g ∧
    (g = 0 → ∃ r : D, Transcendental AA r ∧ AA⟮r⟯ = ⊤) ∧
    (g = 1 → MarkedFrame P (Y i) (Z t (fun j => (Y j:ℤ))) H u v)

theorem WindowModel.split {Y H i t} (h : WindowModel Y H i t P u v) :
    GeometricCase 0 ∨ GeometricCase 1 := by
  rcases h.point.genus with hg|hg
  · obtain ⟨q,_⟩ := exists_projection_pole h.point.trans_v
    obtain ⟨r,_,_,hr,hgen⟩ := S3.genusZeroGenerator q hg
    exact .inl ⟨Y,H,i,t,P,D,_,_,_,u,v,h,hg,fun _ => ⟨r,hr,hgen⟩,by simp⟩
  · exact .inr ⟨Y,H,i,t,P,D,_,_,_,u,v,h,hg,by simp,fun _ => h.marked hg⟩

theorem reduce_geometric (hp : PrimeBudget) (mit : MordellPlaneCurves.Statement)
    {z : Fin 5 → ℤ} (hz : BuchiFive z) (hne : ¬ Consecutive z)
    (hbig : ¬ ∀ i, (z i).natAbs < tower 216) : GeometricCase 0 ∨ GeometricCase 1 := by
  obtain ⟨Y,H,hY,hn,hh⟩ := orient_big hz hne hbig
  obtain ⟨E,field,char,a,c⟩ := large_curve_room hp hY hh
  have mk (i : Fin 5) (hi : i = 0 ∨ i = 1) (hx : Transcendental ℤ (a i)) :
      GeometricCase 0 ∨ GeometricCase 1 := by
    obtain ⟨t,F,ht,hu,hg,p,hl⟩ := c.primitiveRoom hh mit i hi hx
    obtain ⟨D,_,_,_,u,v,h⟩ := pointed_of_low p hx
    exact WindowModel.split (Y:=Y) (H:=H) (i:=i) (t:=t) (P:=F) (u:=u) (v:=v)
      ⟨hY,hn,hh,hi,ht,hu,⟨E,field,char,a,c,hx,hg,p⟩,h,p.positive,p.degree,hl,p.dominates⟩
  exact c.nonconstant.elim (mk 0 (.inl rfl)) (mk 1 (.inr rfl))

theorem integer_height_of_geometric (hp : PrimeBudget) (mit : MordellPlaneCurves.Statement)
    (h0 : ¬ GeometricCase 0) (h1 : ¬ GeometricCase 1)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  Classical.byContradiction fun h => (reduce_geometric hp mit hz hne h).elim h0 h1

#print axioms reduce_geometric
#print axioms integer_height_of_geometric
end
end Buchi.S4
