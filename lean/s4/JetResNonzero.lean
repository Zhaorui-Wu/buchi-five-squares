import JetRes
open Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
variable {A : Type} [CommRing A] {K : Type} [Field K] {n m : ℕ}

theorem jetRes_map (φ : A →+* K) (F U V : A[X]) (n m : ℕ) :
    jetRes (F.map φ) (U.map φ) (V.map φ) n m = (jetRes F U V n m).map φ := by
  have h : (mapRingHom φ).comp C = C.comp φ := by ext; simp
  unfold jetRes
  have h₁ (p : A[X]) : (p.map C).map (mapRingHom φ) = (p.map φ).map C := by
    rw [map_map,map_map,h]
  have h₂ : (C X * V.map C - U.map C).map (mapRingHom φ) =
      C X * (V.map φ).map C - (U.map φ).map C := by
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,h₁,h₁]
    simp
  exact (congrArg₂ (fun p q : K[X][X] => resultant p q n m) (h₁ F).symm h₂.symm).trans
    (resultant_map_map _ _ _ _ _)

private theorem ne_split {F U V : K[X]} (hf : F.Monic) (hd : F.natDegree = n)
    (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m) (hs : F.Splits) (hc : IsCoprime F V) :
    jetRes F U V n m ≠ 0 := by
  have hd' : (F.map C).natDegree = n := (hf.natDegree_map (f := C)).trans hd
  unfold jetRes
  rw [← hd',resultant_eq_prod_eval _ _ _ (jetRes_cap U V hu hv) (hs.map C),
    (hf.map C).leadingCoeff,one_pow,one_mul,hs.roots_map_of_injective C_injective]
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨b,hb,he⟩ := Multiset.mem_map.mp h
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hb
  have hz : F.eval r = 0 := (mem_roots hf.ne_zero).mp hr
  have hh : V.eval r ≠ 0 := by
    intro hV
    obtain ⟨s,t,ht⟩ := hc
    simpa [eval_add,eval_mul,hz,hV] using congrArg (eval r) ht
  have ev (p : K[X]) : eval (C r) (p.map C) = C (eval r p) := by
    rw [eval_map, eval₂_at_apply]
  simp only [eval_sub,eval_mul,eval_C,ev] at he
  exact hh (by simpa [coeff_sub,coeff_X_mul] using congrArg (fun p : K[X] => p.coeff 1) he)

theorem jetRes_ne_zero [IsDomain A] {F U V : A[X]} (hf : F.Monic)
    (hd : F.natDegree = n) (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m)
    (hc : IsCoprime (F.map (algebraMap A (FractionRing A)))
      (V.map (algebraMap A (FractionRing A)))) :
    jetRes F U V n m ≠ 0 := by
  let L := AlgebraicClosure (FractionRing A)
  let φ := (algebraMap (FractionRing A) L).comp (algebraMap A (FractionRing A))
  have hp : IsCoprime (F.map φ) (V.map φ) := by
    unfold φ
    rw [← map_map, ← map_map]
    exact hc.map (mapRingHom (algebraMap (FractionRing A) L))
  have hh := ne_split (U := U.map φ) (hf.map φ) ((hf.natDegree_map φ).trans hd)
    (natDegree_map_le.trans hu) (natDegree_map_le.trans hv) (IsAlgClosed.splits _) hp
  rw [jetRes_map] at hh
  intro he
  exact hh (by rw [he,Polynomial.map_zero])

theorem jetRes_derivative_coprime [IsDomain A] {F : A[X]} (s : A) (hs : s ≠ 0) (k : ℕ)
    (h : (F.map (algebraMap A (FractionRing A))).Separable) :
    IsCoprime (F.map (algebraMap A (FractionRing A)))
      ((C s * F.derivative ^ k).map (algebraMap A (FractionRing A))) := by
  let φ := algebraMap A (FractionRing A)
  have hh : φ s ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr hs
  have hm : IsCoprime (F.map φ) ((F.map φ).derivative) := h
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,← derivative_map,
    isCoprime_mul_unit_left_right (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hh))]
  exact hm.pow_right

#print axioms jetRes_ne_zero
end
end Buchi.S4.Window.NF.RR.JD
