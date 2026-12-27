import VanishingContact
import PairFactorBase
import RootWindow
import PairWeight

open Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06 MvPolynomial
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap

abbrev Slot := Fin (2*D+1)
abbrev Edge := Fin 10 × Bool
abbrev Lab := Fin 4 ⊕ Fin 5 ⊕ (Edge × Bool) ⊕ (Slot × Bool)
abbrev Eqn := Unit ⊕ Fin 5 ⊕ Edge ⊕ Slot
abbrev Poly := MvPolynomial Lab ℤ

def x : Lab := .inl 0
def y : Lab := .inl 1
def t : Lab := .inl 2
def u : Lab := .inl 3
def root (i : Fin 5) : Lab := .inr (.inl i)
def part (e : Edge) (b : Bool) : Lab := .inr (.inr (.inl (e,b)))
def index (j : ℕ) : Slot := ⟨min j (2*D), Nat.lt_succ_of_le (min_le_right _ _)⟩
def coord (j : Slot) (b : Bool) : Lab := .inr (.inr (.inr (j,b)))
def v (j : ℕ) := coord (index j) false
def w (j : ℕ) := coord (index j) true
def endpoint (e : Edge) : Fin 5 := if e.2 then pairR e.1 else pairL e.1
def md (e : Edge) : MarkData Lab Eqn :=
  ⟨endpoint e, part e false, part e true, .inr (.inr (.inl e)), .inr (.inl (endpoint e))⟩
def pairs (a : Fin 10) : Poly := X (part (a,false) false) * X (part (a,true) false)
def equations (s : ℤ) : Eqn → Poly
  | .inl _ => X x - (s : Poly) - X t
  | .inr (.inl i) => sqRelation x y root i
  | .inr (.inr (.inl e)) => X (root (endpoint e)) - X (part e false) * X (part e true)
  | .inr (.inr (.inr j)) => X (coord j false) - (X u * X y ^ j.val + X t * X (coord j true))

private theorem count (n : ℕ) :
    Fintype.card (Fin 4 ⊕ Fin 5 ⊕ (Edge × Bool) ⊕ (Fin (2*n+1) × Bool)) ≤ 71+4*n ∧
    Fintype.card (Unit ⊕ Fin 5 ⊕ Edge ⊕ Fin (2*n+1)) ≤ 71+4*n := by
  simp only [Edge,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_unit]
  omega

theorem cards : Fintype.card Lab ≤ Numeric.a ∧ Fintype.card Eqn ≤ Numeric.a :=
  count D

theorem valid (s : ℤ) (e : Edge) : (md e).Valid (equations s) x y root :=
  ⟨by simp [md, part], rfl, rfl⟩

theorem moment_mem (s : ℤ) (j : ℕ) (hj : j ≤ 2*D) :
    X (v j) - (X u * X y ^ j + X t * X (w j)) ∈ Set.range (equations s) := by
  refine ⟨.inr (.inr (.inr (index j))), ?_⟩
  simp only [equations, v, w, index, min_eq_left hj]

#print axioms cards
#print axioms moment_mem
end
end Buchi.S5.Input
