import SeedMatrixLinear

open Module Polynomial
open Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {n : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem matrix_action {A : Type} [CommRing A] (φ : A →+* K)
    (p N₂ N₃ : Fin n → A) (v : Basis (Fin n) K F) (d X Y : F)
    (hd : algebraMap K F (φ (planeGram p).det) = d)
    (hx : φ.mapMatrix (planeNumerator p N₂) = Algebra.leftMulMatrix v (d*X))
    (hy : φ.mapMatrix (planeNumerator p N₃) = Algebra.leftMulMatrix v (d*Y)) :
    φ.mapMatrix (seedV p N₂ N₃) = Algebra.leftMulMatrix v (d^3 * Y^2) ∧
    ∀ i : Fin 6, φ.mapMatrix (seedW p N₂ N₃ i) =
      Algebra.leftMulMatrix v (d^3 * ![X^3,X*Y,X^2,Y,X,1] i) := by
  have hg : φ.mapMatrix (seedG p) = Algebra.leftMulMatrix v d := by
    rw [← hd,← mul_one (algebraMap K F _),← Algebra.smul_def,map_smul,map_one]
    ext i j
    by_cases h : i = j <;> simp [seedG,h]
  constructor
  · rw [seedV,map_mul,map_mul,hy,hg,← map_mul,← map_mul]
    congr 1
    ring
  intro i
  fin_cases i <;> dsimp [seedW] <;>
    simp only [map_mul φ.mapMatrix,hx,hy,hg,← map_mul (Algebra.leftMulMatrix v)] <;>
    congr 1 <;> ring

variable {E : IntermediateField ℚ AA}
  [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Algebra AA F] [Algebra (Polynomial AA) F] [IsScalarTower (Polynomial AA) K F]
  [Algebra.IsSeparable K F] {A : ℤ} {a x : F}

omit [IsFractionRing (Polynomial AA) K] in
private theorem seed_action (q : Fin n → Polynomial ℤ) (N₂ N₃ : Fin n → Polynomial E)
    (hn : 0 < n) (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0) :
    let p := scaledOver E A q
    let X := sectionValue A q a x N₂
    let Y := sectionValue A q a x N₃
    ∃ d : F, d ≠ 0 ∧
      (toBase E K).mapMatrix (seedV p N₂ N₃) = Algebra.leftMulMatrix v (d * Y^2) ∧
      ∀ i : Fin 6, (toBase E K).mapMatrix (seedW p N₂ N₃ i) =
        Algebra.leftMulMatrix v (d * ![X^3,X*Y,X^2,Y,X,1] i) := by
  intro p X Y
  let d := Polynomial.aeval a ((planeGram p).det.map E.val.toRingHom)
  let φ := toBase E K
  have hφ (z : Polynomial E) : algebraMap K F (φ z) =
      Polynomial.aeval a (z.map E.val.toRingHom) := by
    rw [← hev,IsScalarTower.algebraMap_apply (Polynomial AA) K F]
    rfl
  have ha := planeAction (scaledOver E A q) φ ((A:F)*x) v hv (by
    simp_rw [hφ,scaledOver_map]
    exact scaledRelation q hn hy)
  have hN (N : Fin n → Polynomial E) : φ.mapMatrix (planeNumerator p N) =
      Algebra.leftMulMatrix v (d * sectionValue A q a x N) := by
    rw [numeratorAction p N φ _ v ha]
    simp_rw [hφ]
    exact congrArg (Algebra.leftMulMatrix v) (sectionSpec q N hn v hv hev hy).symm
  exact ⟨d^3,pow_ne_zero _ (gramEvalNe (E := E) q hn v hv hev hy),
    matrix_action φ p N₂ N₃ v d X Y (hφ _) (hN N₂) (hN N₃)⟩

/-- The cleared linear system is equivalent to the cubic equation in the
    function field, coefficient by coefficient over the algebraic closure. -/
theorem seed_matrix_iff (q : Fin n → Polynomial ℤ) (N₂ N₃ : Fin n → Polynomial E)
    (hn : 0 < n) (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (c : Fin 6 → AA) :
    let p := scaledOver E A q
    let X := sectionValue A q a x N₂
    let Y := sectionValue A q a x N₃
    Y^2 = ∑ i, c i • ![X^3,X*Y,X^2,Y,X,1] i ↔
      ∀ j k t, (((seedV p N₂ N₃ j k).coeff t):AA) =
        ∑ i, c i * (((seedW p N₂ N₃ i j k).coeff t):AA) := by
  intro p X Y
  obtain ⟨d,hd,hV,hW⟩ := seed_action q N₂ N₃ hn v hv hev hy
  exact seed_matrix_linear hn v hev (seedV p N₂ N₃) (seedW p N₂ N₃) hd hV hW c

/-- The corresponding homogeneous system detects exactly the scalar
    relations between the six functions with distinct pole orders. -/
theorem seed_matrix_zero_iff (q : Fin n → Polynomial ℤ) (N₂ N₃ : Fin n → Polynomial E)
    (hn : 0 < n) (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (c : Fin 6 → AA) :
    let p := scaledOver E A q
    let X := sectionValue A q a x N₂
    let Y := sectionValue A q a x N₃
    0 = ∑ i, c i • ![X^3,X*Y,X^2,Y,X,1] i ↔
      ∀ j k t, 0 = ∑ i, c i * (((seedW p N₂ N₃ i j k).coeff t):AA) := by
  intro p X Y
  obtain ⟨d,hd,_,hW⟩ := seed_action q N₂ N₃ hn v hv hev hy
  simpa only [Matrix.zero_apply,Polynomial.coeff_zero,IntermediateField.coe_zero] using
    seed_matrix_linear (Y := 0) hn v hev 0 (seedW p N₂ N₃) hd (by simp) hW c

#print axioms seed_matrix_iff
#print axioms seed_matrix_zero_iff

end
end Buchi.S4
