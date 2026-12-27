import BoundaryFactorsChart

/-! A lower bound on each local vanishing order and one global upper
degree bound suffice. In particular the list of branches need not have
distinct slopes, and no factorization of the plane equation is assumed. -/

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S3.Param MvPolynomial
open Buchi.S2.ProjectChoice
open scoped Classical
namespace Buchi.S2.BoundaryFactors
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {ι : Type} [Fintype ι]

theorem roots_exhaust {K : Type} [Field K] [DecidableEq K]
    (q : Polynomial K) (a : ι → K) (w : ι → ℕ)
    (hd : q.natDegree ≤ ∑ p, w p)
    (hm : ∀ z, (∑ p, if a p = z then w p else 0) ≤ q.rootMultiplicity z) :
    q.natDegree = ∑ p, w p ∧ ∀ z ∈ q.roots, ∃ p, w p ≠ 0 ∧ a p = z := by
  let B := (Finset.univ : Finset ι).val.bind fun p => Multiset.replicate (w p) (a p)
  have hc : B.card = ∑ p, w p := by
    unfold B
    rw [Multiset.card_bind]
    simp only [Function.comp_def, Multiset.card_replicate]
    rfl
  have hsub : B ≤ q.roots := by
    refine Multiset.le_iff_count.mpr fun z => ?_
    unfold B
    rw [Multiset.count_bind, Polynomial.count_roots]
    simp only [Multiset.count_replicate]
    exact hm z
  have hdeg := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' q)
  rw [hc] at hdeg
  have he := Multiset.eq_of_le_of_card_le hsub
    ((Polynomial.card_roots' q).trans (hd.trans hc.ge))
  refine ⟨le_antisymm hd hdeg, fun z hz => ?_⟩
  rw [← he] at hz
  obtain ⟨p,_,hp⟩ := Multiset.mem_bind.mp hz
  obtain ⟨hw,ha⟩ := Multiset.mem_replicate.mp hp
  exact ⟨p,hw,ha.symm⟩

def slope (P : ι → FourBranch AA) (i : Fin 5) (t : ℕ) (p : ι) : AA :=
  Z t (FourBranch.residue P p) / FourBranch.residue P p i

def mass (P : ι → FourBranch AA) (i : Fin 5) (t : ℕ) (z : AA) : ℕ :=
  ∑ p, if slope P i t p = z then weight P p else 0

variable {P : ι → FourBranch AA} {i : Fin 5} {t : ℕ} {F : Binary}

theorem hits_of_orders (hi : ∀ p, boundaryRows P p i ≠ 0)
    (hpos : 0 < F.totalDegree) (hd : (F.totalDegree : ℤ) ≤ FourBranch.degree P)
    (hm : ∀ z, mass P i t z ≤ (chart F).rootMultiplicity z) :
    HitsProjection (top F) (X 0) (X 1) (boundaryRows P) i t := by
  rw [← sum_weight] at hd
  have hd' : F.totalDegree ≤ ∑ p, weight P p := by exact_mod_cast hd
  obtain ⟨he,hroots⟩ := roots_exhaust (chart F) (slope P i t) (weight P)
    ((chart_degree F).trans hd') hm
  have he' := le_antisymm (chart_degree F) (hd'.trans he.ge)
  have hne : chart F ≠ 0 := fun h => hpos.ne (by simpa [h] using he')
  intro x s hx hz
  have hx' : x ≠ 0 := by
    intro h
    have hs := hx.resolve_left (not_not.mpr h)
    have hc : (chart F).coeff F.totalDegree ≠ 0 := by
      rw [← he']
      exact Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [h, chart_axis] at hz
    exact (mul_ne_zero hc (pow_ne_zero _ hs)) hz
  rw [chart_scale F hx'] at hz
  have hr := (Polynomial.mem_roots hne).mpr ((mul_eq_zero.mp hz).resolve_left
    (pow_ne_zero _ hx'))
  obtain ⟨p,hw,hp⟩ := hroots _ hr
  have hn : FourBranch.residue P p i ≠ 0 := hi ⟨p,fun h => hw (by simp [weight,h])⟩
  apply hit_of_direction hi hx hw
  rw [mul_comm]
  exact ((div_eq_div_iff hn hx').mp hp).symm

/-- It is enough to check the bound at directions of positive-weight
branches. Coincident slopes still contribute their combined weight. -/
theorem hits_of_branch_orders (hi : ∀ p, boundaryRows P p i ≠ 0)
    (hpos : 0 < F.totalDegree) (hd : (F.totalDegree : ℤ) ≤ FourBranch.degree P)
    (hm : ∀ p : BoundaryIndex P, mass P i t (slope P i t p.val) ≤
      (chart F).rootMultiplicity (slope P i t p.val)) :
    HitsProjection (top F) (X 0) (X 1) (boundaryRows P) i t := by
  apply hits_of_orders hi hpos hd
  intro z
  by_cases h : ∃ p : BoundaryIndex P, slope P i t p.val = z
  · obtain ⟨p,rfl⟩ := h
    exact hm p
  · have hz : mass P i t z = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      split
      · next hp =>
          by_contra hw
          exact h ⟨⟨p, fun h' => hw (by simp [weight,h'])⟩, hp⟩
      · rfl
    exact hz.le.trans (Nat.zero_le _)

#print axioms hits_of_branch_orders
end
end Buchi.S2.BoundaryFactors
