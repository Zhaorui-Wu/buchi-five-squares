import Mathlib

/-! Select a component through the given geometric generic point. -/
open MvPolynomial
namespace Buchi.S2
theorem kernel_factor {D : Type} [CommRing D] [IsDomain D] [WfDvdMonoid D]
    {R : Type} [CommRing R] [IsDomain R] (φ : D →+* R)
    (P : D) (hne : P ≠ 0) (hz : φ P = 0) :
    ∃ F, Irreducible F ∧ F ∣ P ∧ φ F = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hne rfl).elim
  | unit u hu => exact ((hu.map φ).ne_zero hz).elim
  | mul a i ha hi ih =>
    rw [map_mul,mul_eq_zero] at hz
    rcases hz with h|h
    · exact ⟨i,hi,dvd_mul_right i a,h⟩
    obtain ⟨F,hF,hd,hφ⟩ := ih ha h
    exact ⟨F,hF,dvd_mul_of_dvd_right hd i,hφ⟩

variable {σ : Type} {R : Type} [CommRing R] [IsDomain R]
    (φ : MvPolynomial σ ℤ →+* R)

theorem factor_in_kernel (P : MvPolynomial σ ℤ) (hne : P ≠ 0) (hz : φ P = 0) :
    ∃ F, Irreducible F ∧ F ∣ P ∧ φ F = 0 :=
  kernel_factor φ P hne hz

#print axioms factor_in_kernel
end Buchi.S2
