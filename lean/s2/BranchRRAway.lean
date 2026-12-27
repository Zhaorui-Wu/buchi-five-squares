import BranchRRZero
import FourPlaneAvoid

/-! The RR determinant does not vanish identically on the signed
four-root curve. A common direction comes from a zero of one fixed
nonzero cubic section on the source, so its first ratio lies in a
finite set. We never assume the determinant is irreducible. -/

open AlgebraicFunctionFields.V Module MvPolynomial
namespace Buchi.S2
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {S U : Dv k F} {f g h : F} {n : ℕ}
  {w : Basis (Fin n) k (pImpl (S+U))} {A B : Matrix (Fin n) (Fin n) k}

private theorem rr_scalar {D : Dv k F} (a : k) (hf : f ∈ pImpl D) :
    algebraMap k F a * f ∈ pImpl D := by
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ a hf

private theorem rr_cube_diff {E : Dv k F} {x y x' y' : F}
    (hx' : x' ∈ pImpl S) (hy : y ∈ pImpl S) (hy' : y' ∈ pImpl S)
    (he : x-x' ∈ pImpl (S-E)) (hf : y-y' ∈ pImpl (S-E)) :
    x*y^2-x'*y'^2 ∈ pImpl (S+S+S-E) := by
  rw [show x*y^2-x'*y'^2 = (x-x')*y*y + (y-y')*(y+y')*x' by ring,
    show S+S+S-E = S-E+S+S by abel]
  exact Submodule.add_mem _ (mulMemAdd_2 (mulMemAdd_2 he hy) hy)
    (mulMemAdd_2 (mulMemAdd_2 hf (Submodule.add_mem _ hy hy')) hx')

private theorem rr_cubic_mem (r : FourKind) {E : Dv k F} {x y x' y' z : F}
    (hx : x ∈ pImpl S) (hy : y ∈ pImpl S) (hz : z ∈ pImpl S)
    (hx' : x' ∈ pImpl S) (hy' : y' ∈ pImpl S)
    (he : x-x' ∈ pImpl (S-E)) (hf : y-y' ∈ pImpl (S-E))
    (hc : r.cubicVal x' y' z = 0) :
    r.cubicVal x y z ∈ pImpl (S+S+S-E) := by
  have hez : z-z ∈ pImpl (S-E) := by simp
  let D := pImpl (S+S+S-E)
  have hnat (m : ℕ) {a : F} (ha : a ∈ D) : (m:F)*a ∈ D := by
    rw [← nsmul_eq_mul]
    exact D.nsmul_mem ha m
  have h₁ := D.sub_mem (rr_cube_diff hy' hz hz hf hez) (rr_cube_diff hz hy hy' hez hf)
  have h₂ := D.sub_mem (rr_cube_diff hz hx hx' hez he) (rr_cube_diff hx' hz hz he hez)
  have h₃ := D.sub_mem (rr_cube_diff hx' hy hy' he hf) (rr_cube_diff hy' hx hx' hf he)
  have hsum := D.add_mem (D.add_mem h₁ (hnat r.j h₂)) (hnat r.last h₃)
  rw [← sub_zero (r.cubicVal x y z),← hc]
  unfold FourKind.cubicVal
  convert hsum using 1
  ring

private theorem rr_cubic_scale (r : FourKind) {x y z : k} (t : k) (h : F)
    (hz : z ≠ 0) (hc : r.cubicVal x (y-t*z) z = 0) :
    r.cubicVal (algebraMap k F (x/z)*h) (algebraMap k F (y/z-t)*h) h = 0 := by
  have he : r.cubicVal (x/z) (y/z-t) 1 = r.cubicVal x (y-t*z) z / z^3 := by
    unfold FourKind.cubicVal
    field_simp
  rw [hc,zero_div] at he
  calc
    _ = algebraMap k F (r.cubicVal (x/z) (y/z-t) 1) * h^3 := by
      simp only [FourKind.cubicVal,map_add,map_sub,map_mul,map_pow,map_one,map_natCast]
      ring
    _ = 0 := by rw [he,map_zero,zero_mul]

private theorem rr_ratio_unique (q : valuationSubringInProof k F) :
    Set.Subsingleton {x : k | f - algebraMap k F x * h ∈ pImpl (S - Finsupp.single q 1) ∧
      h ∉ pImpl (S - Finsupp.single q 1)} := by
  rintro x ⟨hx,hn⟩ y ⟨hy,_⟩
  by_contra hxy
  apply hn
  have hD := (pImpl (S - Finsupp.single q 1)).sub_mem hy hx
  rw [show f - algebraMap k F y * h - (f - algebraMap k F x * h) =
    algebraMap k F (x-y) * h by rw [map_sub]; ring] at hD
  have h' := rr_scalar (x-y)⁻¹ hD
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hxy),map_one,one_mul] at h'

variable [IsAlgClosed k] [submoduleInProof_4 k F]

private theorem rr_chart (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g)) {x y : k}
    {q : valuationSubringInProof k F}
    (hx : f - algebraMap k F x * h ∈ pImpl (S - Finsupp.single q 1))
    (hy : g - algebraMap k F y * h ∈ pImpl (S - Finsupp.single q 1)) :
    h ∉ pImpl (S - Finsupp.single q 1) := by
  intro hh
  have ha := (pImpl _).add_mem hx (rr_scalar x hh)
  have hb := (pImpl _).add_mem hy (rr_scalar y hh)
  rw [sub_add_cancel,addIff_4 hf] at ha
  rw [sub_add_cancel,addIff_4 hg] at hb
  have h₁ := ha q
  have h₂ := hb q
  simp only [hs,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply,Finsupp.neg_apply,
    Finsupp.inf_apply,Finsupp.single_eq_same] at h₁ h₂
  omega

theorem rr_away [CharZero k] (r : FourKind) (t : k) (a b c d : Bool)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g)) (hh : h ∈ pImpl S)
    (hu : pImpl U = ⊥)
    (he : ∀ j, h * (w j).val = f * (∑ i, algebraMap k F (A i j) * (w i).val) +
      g * (∑ i, algebraMap k F (B i j) * (w i).val))
    (hc : r.cubicVal f (g - algebraMap k F t * h) h ≠ 0) :
    r.Away (FourKind.onRoots t a b c d (rrMatrix A B).det) := by
  classical
  let D := natDegreeBound k (r.cubicVal f (g - algebraMap k F t * h) h) + (S+S+S)
  let I (q : valuationSubringInProof k F) :=
    {x : k | f - algebraMap k F x * h ∈ pImpl (S - Finsupp.single q 1) ∧
      h ∉ pImpl (S - Finsupp.single q 1)}
  refine r.away_of_finite t a b c d _ (⋃ q ∈ D.support, I q)
    (D.support.finite_toSet.biUnion (fun q _ => (rr_ratio_unique q).finite)) ?_
  intro x y z hz hd hc'
  obtain ⟨hm,hn⟩ := rrPencil_mem hf hg hs
  obtain ⟨q,hx,hy⟩ := rr_zero hm hn hh hu he hz hd
  have hy' : g - algebraMap k F t * h - algebraMap k F (y/z-t) * h ∈
      pImpl (S - Finsupp.single q 1) := by
    rw [map_sub,show g - algebraMap k F t * h -
      (algebraMap k F (y/z)-algebraMap k F t)*h = g-algebraMap k F (y/z)*h by ring]
    exact hy
  have hh' := rr_cubic_mem r hm ((pImpl S).sub_mem hn (rr_scalar t hh)) hh
    (rr_scalar _ hh) (rr_scalar _ hh) hx hy' (rr_cubic_scale r t h hz hc')
  rw [addIff_4 hc,← add_sub_assoc] at hh'
  have hq := hh' q
  change 0 ≤ (D - Finsupp.single q 1 : Dv k F) q at hq
  rw [Finsupp.sub_apply,Finsupp.single_eq_same] at hq
  exact Set.mem_iUnion₂.mpr ⟨q,Finsupp.mem_support_iff.mpr (by omega),
    hx,rr_chart hf hg hs hx hy⟩

#print axioms rr_away
end
end Buchi.S2
