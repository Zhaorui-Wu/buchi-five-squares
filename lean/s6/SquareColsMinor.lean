import SquareCols
import SecondMaps
import SecondRows

open Arithmetic.WittCoordinateVanishing.Buchi06
open Polynomial Buchi.S6.Lattice
namespace Buchi.S6
noncomputable section
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "B" => (squareBlocks p)
local notation "Poly" => MvPolynomial XY k
local notation "V" => (planeWitt k p 1)

private theorem squareExtract (i : Fin 5) (f : ∀ b : B, Fin (squareWidth p i b) → k)
    (b : B) (hb : 0 < secondCap p b)
    (hprev : ∀ c, @LT.lt _ (squareOrderBlocks p).toLT c b → f c = 0)
    (ψ : Poly →ₐ[k] Poly) (j : Fin 5) (m r : ℕ)
    (diag : ∀ q : k[X], (ψ (blockPoly k b.val.1 (squareU p b) q)).coeff
        (fill b.val.1 (squareU p b) r) = 0 → (taylor (centre k i j) q).coeff m = 0)
    (off : ∀ (a : XY →₀ ℕ), blank a → ∀ u : ℕ,
        @LT.lt _ (triOrder p).toLT (squareTag p b) ⟨a,u⟩ →
        ∀ q : k[X], (ψ (blockPoly k a u q)).coeff (fill b.val.1 (squareU p b) r) = 0)
    (hz : (ψ (squareCols k p i f)).coeff (fill b.val.1 (squareU p b) r) = 0) :
    (taylor (centre k i j) ((degreeLTEquiv k _).symm (f b) : k[X])).coeff m = 0 := by
  let φ := (MvPolynomial.lcoeff k (fill b.val.1 (squareU p b) r)).comp ψ.toLinearMap
  apply diag
  exact (squareCols_diag k p i f b hb hprev φ off).symm.trans hz

private theorem squareVisible (i : Fin 5) (b : B) (j : Fin 4) (m : ℕ)
    (hm : m < fourOrders i (secondOrd p b) (secondPrior p b) j) :
    0 < secondCap p b ∧
      (Finsupp.weight (yWeight p) b.val.1 + m < lowOrder p ∨
       i.succAbove j < i ∧ 2*m + Finsupp.weight (yWeight p) b.val.1 < squareOrder p) := by
  unfold fourOrders at hm
  split_ifs at hm with hj
  · obtain ⟨hc,h⟩ := (squarePrior_iff p b m).mp hm
    exact ⟨(Nat.zero_le _).trans_lt hc, h.imp_right
      (fun hs => ⟨(Fin.succAbove_lt_iff_castSucc_lt i j).mpr hj, hs⟩)⟩
  · obtain ⟨hc,h⟩ := (squareOrd_iff p b m).mp hm
    exact ⟨(Nat.zero_le _).trans_lt hc, Or.inl h⟩

/-- The actual second-round maps supply the triangular minor once the
    two substitutions have the stated ordinary and squared diagonal rules. -/
theorem squareMinor (i : Fin 5)
    (lo_diag : ∀ (j : Fin 5), j ≠ i → ∀ (a : XY →₀ ℕ), blank a →
      ∀ (u : ℕ) (q : k[X]) (m : ℕ),
        (secondChange k p i j V (blockPoly k a u q)).coeff (fill a u m) = 0 →
        (taylor (centre k i j) q).coeff m = 0)
    (lo_off : ∀ (j : Fin 5), j ≠ i → ∀ (a a' : XY →₀ ℕ), blank a → blank a' →
      ∀ (u u' : ℕ), @LT.lt _ (triOrder p).toLT ⟨a,u⟩ ⟨a',u'⟩ →
      ∀ (q : k[X]) (m : ℕ),
        (secondChange k p i j V (blockPoly k a' u' q)).coeff (fill a u m) = 0)
    (sq_diag : ∀ (j : Fin 5), j ≠ i → ∀ (a : XY →₀ ℕ), blank a →
      ∀ (u : ℕ) (q : k[X]) (m : ℕ),
        (secondChange k p i j (V ^ 2) (blockPoly k a u q)).coeff
          (fill a u (2*m + Finsupp.weight (yWeight p) a)) = 0 →
        (taylor (centre k i j) q).coeff m = 0)
    (sq_off : ∀ (j : Fin 5), j ≠ i → ∀ (a a' : XY →₀ ℕ), blank a → blank a' →
      ∀ (u u' : ℕ), @LT.lt _ (triOrder p).toLT ⟨a,u⟩ ⟨a',u'⟩ →
      ∀ (q : k[X]) (m : ℕ),
        (secondChange k p i j (V ^ 2) (blockPoly k a' u' q)).coeff
          (fill a u (2*m + Finsupp.weight (yWeight p) a)) = 0) :
    TaylorMinor k ((offendingSpace p k).map (mixedRows i (secondLo k p i) (secondSq k p i)))
      i (secondCap p) (secondOrd p) (secondPrior p) := by
  let L := mixedRows i (secondLo k p i) (secondSq k p i)
  refine ⟨squareOrderBlocks p, L.comp (squareCols k p i),
    fun f => ⟨_, squareCols_mem k p i f, rfl⟩, ?_⟩
  intro f hf b hprev j m hm
  obtain ⟨hb, h⟩ := squareVisible p i b j m hm
  have ha := squareBlank p b
  have hj := Fin.succAbove_ne i j
  have hbase (r : ℕ) : fill b.val.1 (squareU p b) r baseG < squareOrder p := by
    change fill b.val.1 (squareU p b) r u0 < squareOrder p
    simpa only [fill, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne uv,
      ha.1, zero_add, add_zero] using squareU_lt p b hb
  rcases h with h | ⟨hji,h⟩
  · refine squareExtract k p i f b hb hprev (secondChange k p i _ V) (i.succAbove j) m m
      (fun q => lo_diag _ hj _ ha _ q m)
      (fun a ha' u hu q => lo_off _ hj _ a ha ha' _ u hu q m) ?_
    have hz : secondLo k p i ⟨i.succAbove j, hj⟩ (squareCols k p i f) = 0 :=
      congrFun (congrArg Prod.fst hf) ⟨i.succAbove j, hj⟩
    have hx := secondLo_coeff k p i ⟨i.succAbove j, hj⟩ (squareCols k p i f)
      (fill b.val.1 (squareU p b) m)
    rw [hz, AddMonoidAlgebra.coeff_zero, y_fill, ite_eq_left ⟨hbase m, h⟩] at hx
    exact hx.symm
  · let r := 2*m + Finsupp.weight (yWeight p) b.val.1
    refine squareExtract k p i f b hb hprev (secondChange k p i _ (V ^ 2)) (i.succAbove j) m r
      (fun q => sq_diag _ hj _ ha _ q m)
      (fun a ha' u hu q => sq_off _ hj _ a ha ha' _ u hu q m) ?_
    have hz : secondSq k p i ⟨i.succAbove j, hji⟩ (squareCols k p i f) = 0 :=
      congrFun (congrArg Prod.snd hf) ⟨i.succAbove j, hji⟩
    have hv : fill b.val.1 (squareU p b) r v0 < squareOrder p := by
      simp [fill, ha.2, Ne.symm uv, r, h]
    have hx := secondSq_coeff k p i ⟨i.succAbove j, hji⟩ (squareCols k p i f)
      (fill b.val.1 (squareU p b) r)
    rw [hz, AddMonoidAlgebra.coeff_zero, ite_eq_left ⟨hbase r, hv⟩] at hx
    exact hx.symm

#print axioms squareMinor
end
end Buchi.S6
