import ProjectChoice

/-! The boundary rows can be extracted directly from branch expansions.
An order is signed: the largest pole is the smallest Laurent order. -/

open IntermediateField Module
namespace Buchi.S2.ProjectChoice
noncomputable section

variable {k : Type} [Field k]

def minOrder (w : Fin 5 → LaurentSeries k) : WithTop ℤ :=
  Finset.univ.inf fun i => (w i).orderTop

def initial (w : Fin 5 → LaurentSeries k) (i : Fin 5) : k :=
  (w i).coeff ((minOrder w).untopD 0)

lemma finite_min {w : Fin 5 → LaurentSeries k} (h : minOrder w < 0) :
    (((minOrder w).untopD 0 : ℤ) : WithTop ℤ) = minOrder w := by
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hr, WithTop.untopD_coe]

lemma initial_ne {w : Fin 5 → LaurentSeries k} (h : minOrder w < 0) : initial w ≠ 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (fun i => (w i).orderTop)
  intro hz
  exact HahnSeries.coeff_orderTop_ne (hi.symm.trans (finite_min h).symm) (congrFun hz i)

theorem Z_coeff (w : Fin 5 → LaurentSeries k) (t : ℕ) (n : ℤ) :
    (Z t w).coeff n = Z t (fun i => (w i).coeff n) := by
  rw [Z, HahnSeries.coeff_sum, Z]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ((t : LaurentSeries k)^i.val) = HahnSeries.C ((t:k)^i.val) := by
    rw [map_pow, map_natCast]
  rw [hc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem Z_order {w : Fin 5 → LaurentSeries k} {t : ℕ}
    (h : minOrder w < 0) (hz : Z t (initial w) ≠ 0) :
    (Z t w).orderTop = minOrder w := by
  refine le_antisymm ?_ (HahnSeries.le_orderTop_iff_forall.mpr ?_)
  · refine (HahnSeries.orderTop_le_of_coeff_ne_zero ?_).trans (finite_min h).le
    rw [Z_coeff]
    exact hz
  · intro n hn
    rw [Z_coeff, Z]
    exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _
      (HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (Finset.inf_le hi)))

variable {F E P : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [CharZero k] [Fintype P]

/-- One projection works simultaneously for the function field and the
actual Laurent expansions, including multiple branches over one image. -/
theorem chooseLaurent {d m : ℕ} (y : Fin 5 → E)
    (hgen : adjoin F (Set.range y) = ⊤) (ρ : P → E →+* LaurentSeries k)
    (h : ∀ p, minOrder (ρ p ∘ y) < 0) (i : Fin 5)
    (he : finrank F E ≤ d) (hp : Fintype.card P ≤ d) (hd : d ≤ 8*m) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ U m ∧ F⟮Z t y⟯ = ⊤ ∧
      Function.Injective (fun σ : E →ₐ[F] AlgebraicClosure E => σ (Z t y)) ∧
      BoundaryGood t (fun p => initial (ρ p ∘ y)) i ∧
      ∀ p, (ρ p (Z t y)).orderTop = minOrder (ρ p ∘ y) := by
  obtain ⟨t,ht,hu,hg,hσ,hb⟩ := choose y hgen (fun p => initial (ρ p ∘ y))
    (fun p => initial_ne (h p)) i he hp hd
  refine ⟨t,ht,hu,hg,hσ,hb,fun p => ?_⟩
  rw [show ρ p (Z t y) = Z t (ρ p ∘ y) by simp only
    [Z, map_sum, map_mul, map_pow, map_natCast, Function.comp_apply]]
  exact Z_order (h p) (hb.nonzero p)

#print axioms chooseLaurent
end
end Buchi.S2.ProjectChoice
