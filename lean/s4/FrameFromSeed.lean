import FrameSeedHeight

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF Window.NF.RR NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

variable {K : IntermediateField ℚ AA} [NumberField K] {q : valuationSubringInProof AA D}
local notation "inc" => IntermediateField.inclusion

theorem Seed.framed (f : Seed E P u v q l) (hl : 1 ≤ l)
    (hg : genusImpl AA D = 1) (hq : q.valuationIdentity v < 0) :
    Framed P u v l := by
  obtain ⟨F,_,j,r,s,t,hd,hs,hp,ht,hgen⟩ :=
    frame_splitting E (f.b:E) ((f.a:E)*(f.c:E)) ((f.a:E)^2*(f.d:E))
  have hv := f.split_height hl j hs hp ht
  have hr := hv r (by simp)
  have hu := hv s (by simp)
  have hw := hv t (by simp)
  rw [map_mul] at hp
  rw [map_mul,map_pow] at ht
  have hA : ((f.a:E):AA) ≠ 0 := (map_ne_zero E.val).mpr (RingOfIntegers.coe_ne_zero_iff.mpr f.hn)
  have hz := vieta_eval ((algebraMap AA D).comp F.val.toRingHom) hs hp ht
    (x := sectionValue (planeA P) (planeQ P) v u f.N) (z := f.Z) f.eqn
  obtain ⟨m,hm,hx,hy,ha,hb⟩ := frame_cubic hg f.pole hA
    (R := (r:AA)) (S := (s:AA)) (T := (t:AA)) (Z := f.Z) hz
  refine ⟨F,inferInstance,m,by rw [hm]; exact hq,?_,?_⟩
  · refine ⟨⟨hd.trans (Nat.mul_le_mul_left _ f.deg),
      ⟨s-r,hu.1.sub hr.1⟩,⟨t-r,hw.1.sub hr.1⟩,ha.symm,hb.symm,
      seedDiff hl hu.2 hr.2,seedDiff hl hw.2 hr.2,_,hgen f.gen f.spans,
      f.generators hl j hv,_,f.valN.extend j,inc j (f.a:E),-r,?_,?_,?_⟩⟩
    · rw [height_inclusion]; exact f.ha.trans (growHeight (by decide) hl)
    · rw [absoluteLogHeight, Height.logHeight₁_neg]
      exact hr.2.trans (growHeight (by decide) hl)
    · rw [extend_section,hx,show ((-r:F):AA) = -(r:AA) from map_neg F.val r,
        map_neg,← sub_eq_add_neg]
      rfl
  · rw [hy]; exact f.ordinate j

#print axioms Seed.framed
end
end Buchi.S4
