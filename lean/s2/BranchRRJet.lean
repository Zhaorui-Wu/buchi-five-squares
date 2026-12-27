import BranchRRGerm

/-! Simultaneous jet interpolation along any finite subdivisor of a
single hyperplane section. It is crucial that the twist has no sections:
both the original and the residual complete systems have the expected rank. -/
open AlgebraicFunctionFields.V Module
namespace Buchi.S2
noncomputable section
variable {k F I : Type} [Field k] [Field F] [Algebra k F] [Fintype I]
    (p : I → valuationSubringInProof k F) (n : I → ℕ)
    (ι : I → F →ₐ[k] LaurentSeries k)
    (ho : ∀ i x, x ≠ 0 → (ι i x).order = (p i).valuationIdentity x)

def rrJets (A : Dv k F) :
    pImpl A →ₗ[k] (∀ i, Fin (n i) → k) :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (PowerSeries.coeff j.val).comp (rrGerm A (p i) (ι i) (ho i))

def rrJetDiv : Dv k F := ∑ i, Finsupp.single (p i) (n i : ℤ)

theorem rrJetDiv_degree : (rrJetDiv p n).degree = ((∑ i, n i : ℕ) : ℤ) := by
  simp [rrJetDiv,map_sum,Finsupp.degree_single]

theorem rrJetDiv_at (hp : Function.Injective p) (i : I) :
    rrJetDiv p n (p i) = n i := by
  classical
  simp [rrJetDiv,Finsupp.finsetSum_apply,Finsupp.single_apply,hp.eq_iff]

theorem rrJetDiv_off (q : valuationSubringInProof k F) (hq : q ∉ Set.range p) :
    rrJetDiv p n q = 0 := by
  classical
  have h : ∀ i, p i ≠ q := fun i hi => hq ⟨i,hi⟩
  simp [rrJetDiv,Finsupp.finsetSum_apply,h]

variable {S U : Dv k F} {l : F}

theorem rrJetDiv_section (hp : Function.Injective p) (hl : l ≠ 0)
    (hm : l ∈ pImpl S) (hv : ∀ i, (n i : ℤ) ≤ S (p i) + (p i).valuationIdentity l) :
    l ∈ pImpl (S - rrJetDiv p n) := by
  apply (valuationIdentityIff_3 hl).mpr
  intro q
  rw [Finsupp.sub_apply]
  by_cases h : q ∈ Set.range p
  · obtain ⟨i,rfl⟩ := h
    rw [rrJetDiv_at p n hp i]
    have := hv i
    omega
  rw [rrJetDiv_off p n q h,sub_zero]
  exact (valuationIdentityIff_3 hl).mp hm q

theorem rrJets_ker (hp : Function.Injective p)
    (x : LinearMap.ker (rrJets p n ι ho (S+U))) :
    x.val.val ∈ pImpl ((S - rrJetDiv p n)+U) := by
  by_cases hx : x.val.val = 0
  · rw [hx]
    exact zero_mem _
  rw [show S - rrJetDiv p n + U = (S+U) - rrJetDiv p n by abel]
  apply rrJetDiv_section p n hp hx x.val.property
  intro i
  apply rrGerm_order _ _ (ι i) (ho i) x.val hx
  intro j
  exact congrFun (congrFun (LinearMap.mem_ker.mp x.property) i) j

variable [IsAlgClosed k] [submoduleInProof_4 k F]

theorem rrJets_surjective (hp : Function.Injective p) (hl : l ≠ 0)
    (hm : l ∈ pImpl S) (hv : ∀ i, (n i : ℤ) ≤ S (p i) + (p i).valuationIdentity l)
    (hd : U.degree = (genusImpl k F : ℤ) - 1) (hu : pImpl U = ⊥) :
    Function.Surjective (rrJets p n ι ho (S+U)) := by
  let L := rrJets p n ι ho (S+U)
  let j : LinearMap.ker L →ₗ[k] pImpl ((S - rrJetDiv p n)+U) :=
    { toFun := fun x => ⟨x.val.val,rrJets_ker p n ι ho hp x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := by
    intro x y h
    have he := congrArg (fun z : pImpl ((S - rrJetDiv p n)+U) => z.val) h
    exact Subtype.ext (Subtype.ext he)
  have hdim := LinearMap.finrank_le_finrank_of_injective hj
  have h₁ := rrTwist_rank hd hu hl hm
  have h₂ := rrTwist_rank hd hu hl (rrJetDiv_section p n hp hl hm hv)
  rw [map_sub,rrJetDiv_degree] at h₂
  have h₃ := L.finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp
  change LinearMap.range L = ⊤
  apply Submodule.eq_of_le_of_finrank_eq le_top
  have h₄ := (LinearMap.range L).finrank_le
  rw [finrank_top]
  rw [Module.finrank_pi_fintype] at h₄ ⊢
  simp only [Module.finrank_pi,Fintype.card_fin] at h₄ ⊢
  omega

theorem rrJet_basis (hp : Function.Injective p) (hl : l ≠ 0)
    (hm : l ∈ pImpl S) (hv : ∀ i, (n i : ℤ) ≤ S (p i) + (p i).valuationIdentity l)
    (hd : U.degree = (genusImpl k F : ℤ) - 1) (hu : pImpl U = ⊥)
    {d : ℕ} (w : Basis (Fin d) k (pImpl (S+U))) :
    ∀ a : ∀ i, Fin (n i) → k, ∃ v : Fin d → k, ∀ i (j : Fin (n i)),
      PowerSeries.coeff j.val
        (∑ m, PowerSeries.C (v m) * rrGerm (S+U) (p i) (ι i) (ho i) (w m)) = a i j := by
  intro a
  obtain ⟨x,hx⟩ := rrJets_surjective p n ι ho hp hl hm hv hd hu a
  refine ⟨fun m => w.repr x m,fun i j => ?_⟩
  simp only [← PowerSeries.smul_eq_C_mul,← map_smul,← map_sum,w.sum_repr]
  exact congrFun (congrFun hx i) j

#print axioms rrJet_basis
end
end Buchi.S2
