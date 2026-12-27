import ContactSpace

open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S9 Buchi.S10

namespace Buchi.S6.Lattice
noncomputable section

def u0 : XY := ⟨(0,0), by decide⟩
def v0 : XY := ⟨(1,0), by decide⟩
theorem uv : u0 ≠ v0 := by decide

def blank (a : XY →₀ ℕ) : Prop := a u0 = 0 ∧ a v0 = 0

def stripBase (a : XY →₀ ℕ) := (a.erase u0).erase v0

def fill (a : XY →₀ ℕ) (m n : ℕ) : XY →₀ ℕ :=
  a + Finsupp.single u0 m + Finsupp.single v0 n

theorem strip_blank (a : XY →₀ ℕ) : blank (stripBase a) := by
  simp [blank, stripBase, uv]

theorem fill_strip (a : XY →₀ ℕ) :
    fill (stripBase a) (a u0) (a v0) = a := by
  ext i
  by_cases hu : i = u0
  · subst i
    simp [fill, stripBase, uv]
  by_cases hv : i = v0
  · subst i
    simp [fill, stripBase, Ne.symm uv]
  simp [fill, stripBase, hu, hv]

theorem fill_inj {a b : XY →₀ ℕ} (ha : blank a) (hb : blank b) (m n i j : ℕ)
    (h : fill a m n = fill b i j) : a = b ∧ m = i ∧ n = j := by
  have hm := DFunLike.congr_fun h u0
  have hn := DFunLike.congr_fun h v0
  simp [fill, uv, Ne.symm uv, ha.1, ha.2, hb.1, hb.2] at hm hn
  subst i j
  exact ⟨add_right_cancel (add_right_cancel h), rfl, rfl⟩

theorem degree_fill (p : ℕ) (a : XY →₀ ℕ) (m n : ℕ) :
    Finsupp.weight (baseWeight p) (fill a m n) = Finsupp.weight (baseWeight p) a + m + n := by
  rw [fill, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single]
  simp [baseWeight, u0, v0]

theorem energy_fill (p : ℕ) (a : XY →₀ ℕ) (m n : ℕ) :
    Finsupp.weight (energy p) (fill a m n) = Finsupp.weight (energy p) a := by
  rw [fill, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single]
  simp [energy, u0, v0]

theorem second_fill (p : ℕ) (a : XY →₀ ℕ) (m n : ℕ) :
    Finsupp.weight (secondEnergy p) ((fill a m n).mapDomain slotEquiv) =
      Finsupp.weight (secondEnergy p) (a.mapDomain slotEquiv) := by
  rw [fill, Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single]
  rw [show secondEnergy p (slotEquiv u0) = 0 by rfl,
      show secondEnergy p (slotEquiv v0) = 0 by exact Nat.zero_mul (p ^ 0)]
  simp

end
end Buchi.S6.Lattice
