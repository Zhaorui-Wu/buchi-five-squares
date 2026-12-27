import PoleBranches

open IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} {K I D : Type} [Field K] [Algebra E K]
  [Field D] [Algebra AA D] {a y : D} {q P : valuationSubringInProof AA D}
  {φ : K →ₐ[E] AA} {m n r s : ℕ} {Δ : Polynomial E}

/-- Increase the allowed pole order by t only on rows that already
have an allowance at infinity. When e*d is zero, every cut is zero.
The rule uses no choice of a place realizing the row. -/
def Row.relax (b : Row K) (d t : ℕ) : Row K :=
  { b with order :=
      b.origin.elim (if b.order < b.e*d then b.order-t else b.order) (fun _ => b.order) }

theorem Row.relax_conj (b : Row K) (d t : ℕ) (σ : K ≃ₐ[E] K) :
    (b.conj σ).relax d t = (b.relax d t).conj σ := by
  rcases b with ⟨o,e,j,y⟩
  cases o <;> rfl

theorem Closed.relax {b : I → Row K} (h : Closed E b) (d t : ℕ) :
    Closed E (fun i => (b i).relax d t) := by
  intro σ i
  obtain ⟨j,hj⟩ := h σ i
  exact ⟨j,(congrArg (fun z => z.relax d t) hj).trans ((b j).relax_conj d t σ)⟩

theorem Row.relax_order (b : Row K) (d t : ℕ) : (b.relax d t).order ≤ b.order := by
  unfold Row.relax
  cases b.origin <;> simp
  split <;> omega

theorem Row.Puiseux.relax [NumberField K] {b : Row K} {p : Fin n → Polynomial E}
    (h : b.Puiseux p) (d t : ℕ) : (b.relax d t).Puiseux p := by
  obtain ⟨κ,u,w,hu,hw,hκ,hjet⟩ := h
  exact ⟨κ,u,w,hu,hw,hκ,fun z j hj hj' => hjet z j hj (hj'.trans (b.relax_order d t))⟩

open scoped Classical in
theorem Row.RealizedAt.relax {b : Row K} (h : b.RealizedAt φ a y q r m n Δ P)
    (hr : 0 < r) (hs : r ≤ s) :
    (b.relax (m+n-Δ.natDegree) (s-r)).RealizedAt φ a y q s m n Δ P := by
  obtain ⟨ι,hv,hx,hy,ho⟩ := h
  refine ⟨ι,hv,hx,hy,?_⟩
  simp only [Row.relax,Row.threshold] at ho ⊢
  cases he : b.origin with
  | some α => simpa only [he,Option.elim_some] using ho
  | none =>
    simp only [he,Option.elim_none] at ho ⊢
    split_ifs at * <;> omega

theorem Row.Realized.relax {b : Row K} (h : b.Realized φ a y q r m n Δ)
    (hr : 0 < r) (hs : r ≤ s) :
    (b.relax (m+n-Δ.natDegree) (s-r)).Realized φ a y q s m n Δ := by
  obtain ⟨Q,hQ⟩ := h
  have hQ' : b.RealizedAt φ a y q r m n Δ Q := hQ
  exact ⟨Q,hQ'.relax hr hs⟩

theorem Covers.relax {b : I → Row K} (h : Covers b φ a y q r m n Δ)
    (hr : 0 < r) (hs : r ≤ s) :
    Covers (fun i => (b i).relax (m+n-Δ.natDegree) (s-r)) φ a y q s m n Δ := by
  intro P hP
  obtain ⟨i,hi⟩ := h P hP
  exact ⟨i,hi.relax hr hs⟩

end Buchi.S4.Window.NF.RR

namespace Buchi.S4
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] {P : Plane} {u v : D}
  {q : valuationSubringInProof AA D} {E : IntermediateField ℚ AA}
  [NumberField E] {r s : ℕ}

/-- The same Galois field, embeddings, rows and Puiseux majorants
work for every larger pole allowance, starting at a positive one. -/
theorem Resolved.shift (h : Resolved P u v q E r) (hr : 0 < r) (hs : r ≤ s) :
    Resolved P u v q E s := by
  obtain ⟨K,I,kF,kN,kA,kG,iF,b,m,φ,hm,hc,he,hα,hb,hcov,hpu⟩ := h
  let Δ := (planeGram (scaledOver E (planeA P) (planeQ P))).det
  let d := m + P.degreeOf 0 - Δ.natDegree
  exact ⟨K,I,kF,kN,kA,kG,iF,fun i => (b i).relax d (s-r),m,φ,
    hm,hc.relax d (s-r),fun i => he i,fun i c => hα i c,
    fun i => (hb i).relax hr hs,hcov.relax hr hs,fun i => (hpu i).relax d (s-r)⟩

theorem Resolved.three (h : Resolved P u v q E 2) : Resolved P u v q E 3 :=
  h.shift (by decide) (by decide)

theorem poleBranches_iff_two : PoleBranches P u v ↔
    ∃ (q : valuationSubringInProof AA D) (L : IntermediateField ℚ AA) (_ : NumberField L),
      q.valuationIdentity v < 0 ∧ finrank ℚ L ≤ B ∧ Resolved P u v q L 2 := by
  constructor
  · rintro ⟨Q,L,hL,hQ,hD,h₂,_⟩
    exact ⟨Q,L,hL,hQ,hD,h₂⟩
  · rintro ⟨Q,L,hL,hQ,hD,h₂⟩
    exact ⟨Q,L,hL,hQ,hD,h₂,h₂.three⟩

#print axioms Resolved.shift
#print axioms Resolved.three
#print axioms poleBranches_iff_two
end Buchi.S4
