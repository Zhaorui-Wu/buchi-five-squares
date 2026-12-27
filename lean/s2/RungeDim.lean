import Mathlib

/-! A dimension-only Runge construction at infinity.  Multiplication by H
costs at most deg G linear conditions per drop, even for repeated factors. -/

open MvPolynomial Module
namespace Buchi.S2.Runge
noncomputable section
local notation "R" => MvPolynomial (Fin 2) ℚ
local notation "J" => Fin 2 →₀ ℕ
local notation "L" => restrictTotalDegree (Fin 2) ℚ
local notation "D" => homogeneousSubmodule (Fin 2) ℚ

private lemma deg_two (u : J) : u.degree = u 0 + u 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private def layerEquiv (n : ℕ) : {u : J // u.degree = n} ≃ Fin (n+1) where
  toFun u := ⟨u.val 0, Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans_eq u.property)⟩
  invFun i := ⟨Finsupp.equivFunOnFinite.symm ![i.val, n-i.val], by
    rw [deg_two]; simp; omega⟩
  left_inv := by
    rintro ⟨u,hu⟩
    rw [deg_two] at hu
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
    omega
  right_inv := by
    intro i
    apply Fin.ext
    simp

private def ballEquiv (n : ℕ) : {u : J // u.degree ≤ n} ≃
    Σ j : Fin (n+1), Fin (j.val+1) where
  toFun u := ⟨⟨u.val.degree, Nat.lt_succ_of_le u.property⟩,layerEquiv _ ⟨u.val,rfl⟩⟩
  invFun z := ⟨((layerEquiv z.1.val).symm z.2).val,
    ((layerEquiv z.1.val).symm z.2).property.trans_le (Nat.le_of_lt_succ z.1.isLt)⟩
  left_inv := by
    intro u
    simp
  right_inv := by
    rintro ⟨⟨j,hj⟩,i⟩
    obtain ⟨⟨u,hu⟩,rfl⟩ := (layerEquiv j).surjective i
    subst j
    exact congrArg (fun x : {v : J // v.degree = u.degree} =>
      (⟨⟨x.val.degree, x.property.trans_lt hj⟩, layerEquiv _ ⟨x.val,rfl⟩⟩ :
        Σ j : Fin (n+1), Fin (j.val+1))) ((layerEquiv u.degree).symm_apply_apply ⟨u,rfl⟩)

private lemma layer_rank (n : ℕ) : finrank ℚ (D n) = n+1 := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change finrank ℚ (restrictSupport ℚ {u : J | u.degree = n}) = _
  rw [finrank_eq_card_basis ((basisRestrictSupport ℚ {u : J | u.degree = n}).reindex
    (layerEquiv n)), Fintype.card_fin]

private lemma ball_rank (n : ℕ) : finrank ℚ (L n) * 2 = (n+1)*(n+2) := by
  change finrank ℚ (restrictSupport ℚ {u : J | u.degree ≤ n}) * 2 = _
  rw [finrank_eq_card_basis ((basisRestrictSupport ℚ {u : J | u.degree ≤ n}).reindex
    (ballEquiv n)), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1), Finset.sum_add_distrib, add_mul,
    Finset.sum_range_id_mul_two]
  simp
  ring

private lemma drop {A : R} {k : ℕ} (hk : 0 < k) (ha : A.totalDegree ≤ k) :
    (A - homogeneousComponent k A).totalDegree < k := by
  rw [totalDegree,Finset.sup_lt_iff hk]
  intro u hu
  change u.degree < k
  rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hu
  split at hu
  · simp at hu
  · exact lt_of_le_of_ne ((le_totalDegree (MvPolynomial.mem_support_iff.mpr (by simpa using hu))).trans ha)
      (by assumption)

private lemma top_ne {F : R} {d : ℕ} (hd : F.totalDegree = d) (hd0 : 0 < d) :
    homogeneousComponent d F ≠ 0 := by
  intro h
  have ha := drop hd0 hd.le
  rw [h,sub_zero,hd] at ha
  exact Nat.lt_irrefl _ ha

private lemma drop_mul {A F H G W : R} {d g h k : ℕ}
    (hf : F.totalDegree = d) (hd : d = g+h) (hh : H.IsHomogeneous h)
    (ht : homogeneousComponent d F = G * H) (hh0 : 0 < h) (hg0 : 0 < g)
    (hk : g ≤ k) (ha : A.totalDegree ≤ k) (hw : W.totalDegree ≤ k-g)
    (hc : homogeneousComponent k A = G * W) :
    (H * A - F * W).totalDegree ≤ k + (h-1) := by
  have hf' := drop (by omega : 0 < d) hf.le
  have ha' := drop (by omega : 0 < k) ha
  rw [ht] at hf'
  rw [hc] at ha'
  rw [show H*A-F*W = H*(A-G*W) - (F-G*H)*W by ring]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_))
  · have := hh.totalDegree_le
    omega
  · omega


/-- Impose divisibility by G on the top layer of a linearly
varying polynomial. The matching quotient is uniquely determined. -/
private theorem slice {S : Type} [AddCommGroup S] [Module ℚ S] [FiniteDimensional ℚ S]
    {k g : ℕ} (hk : g ≤ k) {G : R} (hg : G.IsHomogeneous g) (hn : G ≠ 0)
    (A : S →ₗ[ℚ] R) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Module ℚ T) (_ : FiniteDimensional ℚ T)
      (u : T →ₗ[ℚ] S) (w : T →ₗ[ℚ] R),
      Function.Injective u ∧ finrank ℚ S ≤ finrank ℚ T + g ∧
      ∀ t, (w t).totalDegree ≤ k-g ∧ homogeneousComponent k (A (u t)) = G * w t := by
  let _ : Module.Finite ℚ (D k) := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let _ : Module.Finite ℚ (D (k-g)) := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let U := ↥(D (k-g))
  let π := LinearMap.fst ℚ S U
  let ρ := LinearMap.snd ℚ S U
  let f : (S × U) →ₗ[ℚ] R := ((homogeneousComponent k).comp (A.comp π)) -
    (LinearMap.mulLeft ℚ G).comp ((D (k-g)).subtype.comp ρ)
  have hr (x : S × U) : f x ∈ D k := by
    apply Submodule.sub_mem _ (homogeneousComponent_mem ..)
    have hh : (x.2.val : R).IsHomogeneous (k-g) := x.2.property
    exact (show G * x.2.val ∈ D k from by
      apply (mem_homogeneousSubmodule _ _).mpr
      simpa [Nat.add_sub_of_le hk] using hg.mul hh)
  let φ := f.codRestrict (D k) hr
  have eq (t : ↥φ.ker) : homogeneousComponent k (A t.val.1) = G * t.val.2.val :=
    sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp t.property))
  refine ⟨↥φ.ker,inferInstance,inferInstance,inferInstance,π.comp φ.ker.subtype,
    (D (k-g)).subtype.comp (ρ.comp φ.ker.subtype),?_,?_,?_⟩
  · intro x y hxy
    change x.val.1 = y.val.1 at hxy
    refine Subtype.ext (Prod.ext hxy (Subtype.ext (mul_left_cancel₀ hn ?_)))
    rw [← eq x,← eq y,hxy]
  · have hφ := φ.finrank_range_add_finrank_ker
    have hrank := φ.range.finrank_le
    rw [layer_rank] at hrank
    rw [finrank_prod] at hφ
    change _ + _ = _ + finrank ℚ (D (k-g)) at hφ
    rw [layer_rank] at hφ
    omega
  · intro t
    exact ⟨IsHomogeneous.totalDegree_le t.val.2.property,eq t⟩


private theorem iterate {F G H : R} {d g h : ℕ}
    (hd : F.totalDegree = d) (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (hg0 : 0 < g) (hh0 : 0 < h) (ht : homogeneousComponent d F = G*H)
    (he : g+h=d) (m : ℕ) (hmg : g ≤ m) (i : ℕ) :
    ∃ (S : Type) (_ : AddCommGroup S) (_ : Module ℚ S) (_ : FiniteDimensional ℚ S)
      (a q : S →ₗ[ℚ] R), Function.Injective a ∧ finrank ℚ (L m) ≤ finrank ℚ S + i*g ∧
      ∀ s, (a s).totalDegree ≤ m ∧ (H^i * a s - F * q s).totalDegree ≤ m + i*(h-1) := by
  induction i with
  | zero =>
    refine ⟨↥(L m),inferInstance,inferInstance,inferInstance,(L m).subtype,0,
      Subtype.val_injective,by simp,?_⟩
    intro s
    have hs : s.val.totalDegree ≤ m := (mem_restrictTotalDegree _ _ _).mp s.property
    exact ⟨hs, by simpa using hs⟩
  | succ i ih =>
    obtain ⟨S,_,_,_,a,q,inj,dim,deg⟩ := ih
    let k := m + i*(h-1)
    have hk : g ≤ k := hmg.trans (Nat.le_add_right _ _)
    have hn : G ≠ 0 := by
      intro hG
      exact top_ne hd (by omega) (by rw [ht,hG,zero_mul])
    let c : S →ₗ[ℚ] R := (LinearMap.mulLeft ℚ (H^i)).comp a -
      (LinearMap.mulLeft ℚ F).comp q
    obtain ⟨T,_,_,_,u,w,hu,hT,hc⟩ := slice hk hg hn c
    refine ⟨T,inferInstance,inferInstance,inferInstance,a.comp u,
      (LinearMap.mulLeft ℚ H).comp (q.comp u) + w,inj.comp hu,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro t
      refine ⟨(deg (u t)).1,?_⟩
      change (H^(i+1) * a (u t) - F * (H * q (u t) + w t)).totalDegree ≤ _
      rw [show H^(i+1) * a (u t) - F * (H * q (u t) + w t) =
        H * (H^i * a (u t) - F * q (u t)) - F * w t by ring, Nat.succ_mul, ← add_assoc]
      exact drop_mul hd he.symm hh ht hh0 hg0 hk (deg (u t)).2 (hc t).1 (hc t).2

private lemma dim_gap {m d g : ℕ} (hm : m = d^2) (hg : g < d) :
    finrank ℚ (L (m-d)) + (m+1)*g < finrank ℚ (L m) := by
  have hd : d ≤ m := by nlinarith
  have hv : m = (m-d)+d := by omega
  have h₁ := congrArg (fun t : ℕ => (t+1)*(t+2)) hv
  have h₂ := congrArg (fun t : ℕ => t*d) hv
  have h₃ := Nat.mul_le_mul_left (m+1) hg
  nlinarith only [h₁,h₂,h₃,hm,ball_rank (m-d),ball_rank m]

private lemma exists_nonmultiple {S : Type} [AddCommGroup S] [Module ℚ S]
    [FiniteDimensional ℚ S] {F : R} {d m : ℕ} (hd : F.totalDegree = d)
    (hf : F ≠ 0) (a : S →ₗ[ℚ] R) (ha : Function.Injective a)
    (hdeg : ∀ s, (a s).totalDegree ≤ m) (hr : finrank ℚ (L (m-d)) < finrank ℚ S) :
    ∃ s, ¬ F ∣ a s := by
  by_contra! hall
  let μ : ↥(L (m-d)) →ₗ[ℚ] R := (LinearMap.mulLeft ℚ F).comp (L (m-d)).subtype
  have hle : a.range ≤ μ.range := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨p,hp⟩ := hall s
    have hmem : p ∈ L (m-d) := by
      apply (mem_restrictTotalDegree _ _ _).mpr
      by_cases hn : p = 0
      · simp [hn]
      · have hm := hdeg s
        rw [hp,totalDegree_mul_of_isDomain hf hn,hd] at hm
        omega
    exact ⟨⟨p,hmem⟩, hp.symm⟩
  have h := (Submodule.finrank_mono hle).trans μ.finrank_range_le
  rw [LinearMap.finrank_range_of_inj ha] at h
  exact hr.not_ge h

/-- Construct a Runge auxiliary relation. Only homogeneity and the top-degree
factorization are needed: no coprimality or factorization over an extension. -/
theorem _root_.Buchi.S2.runge_dim {F G H : R} {d g h : ℕ}
    (hd : F.totalDegree = d) (hg : G.IsHomogeneous g) (hh : H.IsHomogeneous h)
    (hg0 : 0 < g) (hh0 : 0 < h) (ht : homogeneousComponent d F = G*H)
    (he : g+h=d) :
    ∃ A Q : R, ¬ F ∣ A ∧ A.totalDegree ≤ d^2 ∧ Q.totalDegree ≤ d^2+(d^2+1)*h ∧
      (H^(d^2+1)*A - F*Q).totalDegree < (d^2+1)*h := by
  let m := d^2
  have hm : m = d^2 := rfl
  have hf : F ≠ 0 := by
    intro hF
    rw [hF,totalDegree_zero] at hd
    omega
  obtain ⟨S,_,_,_,a,q,ha,hr,deg⟩ :=
    iterate hd hg hh hg0 hh0 ht he m (by nlinarith) (m+1)
  have hgap := dim_gap hm (show g < d by omega)
  obtain ⟨s,hs⟩ := exists_nonmultiple hd hf a ha (fun s => (deg s).1) (by omega)
  have hrem : (H^(m+1)*a s - F*q s).totalDegree < (m+1)*h := by
    apply (deg s).2.trans_lt
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.mul_le_mul_left (m+1) hh0
    omega
  refine ⟨a s,q s,hs,(deg s).1,?_,hrem⟩
  by_cases hq : q s = 0
  · simp [hq]
  have hmul : (H^(m+1)*a s).totalDegree ≤ m+(m+1)*h := by
    have hpow := (totalDegree_pow H (m+1)).trans
      (Nat.mul_le_mul_left (m+1) hh.totalDegree_le)
    exact (totalDegree_mul _ _).trans ((add_le_add hpow (deg s).1).trans_eq (add_comm ..))
  have hsub := totalDegree_sub (H^(m+1)*a s) (H^(m+1)*a s - F*q s)
  rw [sub_sub_cancel,totalDegree_mul_of_isDomain hf hq] at hsub
  change (q s).totalDegree ≤ m+(m+1)*h
  omega

end
end Buchi.S2.Runge

