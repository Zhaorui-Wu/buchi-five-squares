import SquareColsBase
import FirstCols
import TriOrder

open Arithmetic.WittCoordinateVanishing.Buchi06
open Polynomial Buchi.S6.Lattice
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "B" => (squareBlocks p)
local notation "Tag" => (Σ _ : XY →₀ ℕ, ℕ)
local notation "Poly" => MvPolynomial XY k

def squareCols (i : Fin 5) :
    (∀ b : B, Fin (squareWidth p i b) → k) →ₗ[k] Poly :=
  blockLin k B (fun b => b.val.1) (squareU p) (squareWidth p i)

theorem squareCols_mem (i : Fin 5) (f : ∀ b : B, Fin (squareWidth p i b) → k) :
    squareCols k p i f ∈ offendingSpace p k :=
  blockLin_mem k B (fun b => b.val.1) (squareU p) (squareWidth p i) (offending p)
    (fun b _ hr => squareCol_mem p b (hr.trans_le (squareWidth_le p i b))) f

/-- Empty blocks have no columns. Assigning their base exponents beyond the
    truncation gives an injective label on the full index set. -/
private def paddedU (b : B) : ℕ :=
  if 0 < secondCap p b then squareU p b else squareOrder p + b.val.2

private def paddedTag (b : B) : Tag := ⟨b.val.1, paddedU p b⟩

private theorem paddedTag_inj : Function.Injective (paddedTag p) := by
  intro a b h
  have ha := congrArg (fun t : Tag => t.1) h
  change a.val.1 = b.val.1 at ha
  have hu : paddedU p a = paddedU p b := congrArg (fun t : Tag => t.2) h
  unfold paddedU at hu
  split_ifs at hu with h₁ h₂ h₃
  · apply squareTag_inj p h₁ h₂
    rw [squareTag, squareTag, ha, hu]
  · have := squareU_lt p a h₁
    omega
  · have := squareU_lt p b h₃
    omega
  · have hj : a.val.2 = b.val.2 := Nat.add_left_cancel hu
    exact Subtype.ext (Sigma.ext ha (heq_of_eq hj))

abbrev squareOrderBlocks : LinearOrder B := by
  letI := triOrder p
  exact LinearOrder.lift' (paddedTag p) (paddedTag_inj p)

private theorem squareCols_pad (i : Fin 5) (f : ∀ b : B, Fin (squareWidth p i b) → k) :
    squareCols k p i f =
      blockLin k B (fun b => b.val.1) (paddedU p) (squareWidth p i) f := by
  unfold squareCols blockLin
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
  have hb : 0 < secondCap p b := (Nat.zero_le _).trans_lt
    (r.isLt.trans_le (squareWidth_le p i b))
  rw [paddedU, ite_eq_left hb]

/-- A triangular coefficient test on the chosen columns reduces to its
    diagonal block once the inputs at all earlier blocks vanish. -/
theorem squareCols_diag (i : Fin 5) (f : ∀ b : B, Fin (squareWidth p i b) → k)
    (b : B) (hb : 0 < secondCap p b)
    (hprev : ∀ c, @LT.lt _ (squareOrderBlocks p).toLT c b → f c = 0)
    (φ : Poly →ₗ[k] k)
    (hoff : ∀ (a : XY →₀ ℕ), blank a → ∀ u : ℕ,
      @LT.lt _ (triOrder p).toLT (squareTag p b) ⟨a,u⟩ →
      ∀ q : k[X], φ (blockPoly k a u q) = 0) :
    φ (squareCols k p i f) =
      φ (blockPoly k b.val.1 (squareU p b) ((degreeLTEquiv k _).symm (f b) : k[X])) := by
  let _ := squareOrderBlocks p
  have he : paddedU p b = squareU p b := ite_eq_left hb
  rw [squareCols_pad, ← he]
  apply blockLin_diag k B (fun c => c.val.1) (paddedU p) (squareWidth p i) f b hprev φ
  intro c hc
  apply hoff _ (squareBlank p c)
  change @LT.lt _ (triOrder p).toLT (paddedTag p b) (paddedTag p c) at hc
  simpa only [paddedTag, he, squareTag] using hc

#print axioms squareCols_mem
#print axioms squareCols_diag
end
end Buchi.S6
