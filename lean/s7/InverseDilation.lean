import InverseLevels
import InverseGap
import InverseOrder

open WittVector Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
local notation "M" => (MvPolynomial Slot R)
local notation "W" => TruncatedWittVector p 22 M
local notation "WX" => TruncatedWittVector p 22 M[X]
local notation "Z" => (truncate 22 (teichmuller p (X : M[X])))
local notation "δ" => (flowMap p (slotScale (C : R →+* R[X]) (rawWt p (m := 21))))
local notation "ι" => (flowMap p (C : M →+* M[X]))

private theorem teich_coeff (x : M[X]) (v : WX) (j : Fin 22) :
    (truncate 22 (teichmuller p x) * v).coeff j = x ^ (p^j.val) * v.coeff j := by
  obtain ⟨a,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := M[X]) v
  rw [← map_mul,coeff_truncate,coeff_truncate,← Buchi.Witt.scale_eq]
  rfl

private theorem order_of_factor {w : Slot → ℕ} (v : W) (j : Fin 22) (d : ℕ)
    (hd : Z ^ d ∣ flowMap p (slotScale C w) v) {a : Index} (ha : a ∈ (v.coeff j).support) :
    d * p ^ j.val ≤ Finsupp.weight w a := by
  apply min_slot_order _ ha
  obtain ⟨b,hb⟩ := hd
  rw [← flowMap_coeff (p := p), hb, ← map_pow, ← map_pow, teich_coeff, ← pow_mul]
  exact dvd_mul_right _ _

variable (p R)

private theorem dilation_eta (w : Slot → ℕ) (h : ∀ j, w (false,j) = p^j.val) :
    flowMap p (slotScale C w) (flowEta p R) = Z * ι (flowEta p R) := by
  apply TruncatedWittVector.ext
  intro j
  simp [teich_coeff,flowMap_coeff,flowEta,slotScale,h]

private theorem dilation_xi : δ (flowXi p R) = Z * ι (flowXi p R) := by
  apply TruncatedWittVector.ext
  intro j
  by_cases hj : j = 0 <;> simp [teich_coeff,flowMap_coeff,flowXi,slotScale,rawWt,hj]

private theorem dilation_lam : δ (flowLam p R) = Z * ι (flowLam p R) := by
  apply TruncatedWittVector.ext
  intro j
  by_cases hj : j = 0 <;> simp [teich_coeff,flowMap_coeff,flowLam,pulse_coeff,slotScale,rawWt,hj]

variable {p R} (T S : WittVector p R) (Y : Fin 5 → WittVector p R)

private theorem dilation_lift (v : WittVector p R) : δ (flowLift v) = ι (flowLift v) := by
  apply TruncatedWittVector.ext
  intro j
  simp [flowMap_coeff,flowLift,slotScale]

private theorem dilation_linear (b : Bool) :
    δ (incLin T S Y b) = Z * ι (incLin T S Y b) := by
  have he : δ (flowEta p R) = Z * ι (flowEta p R) :=
    dilation_eta R p (rawWt p) (fun _ => rfl)
  have hy : δ (flowB (flowLift ∘ Y)) = ι (flowB (flowLift ∘ Y)) := by
    rw [flowB_map,flowB_map]
    congr 1
    funext j
    exact dilation_lift (Y j)
  have hw (i : Fin 5) : δ (flowW (flowLift T) (flowLift S) i) =
      ι (flowW (flowLift T) (flowLift S) i) := by
    rw [flowW_map,flowW_map,dilation_lift,dilation_lift]
  cases b <;> simp only [incLin,linInc,Bool.false_eq_true,↓reduceIte,map_mul,map_add,map_neg,
    he,hy,hw,dilation_xi,dilation_lam] <;> ring

private theorem dilation_remainder (b : Bool) :
    Z ^ 2 ∣ δ (incFull T S Y b - incLin T S Y b) :=
  quadratic_factor δ _ _ _ _ _ _ _ Z
    ⟨_,dilation_eta R p (rawWt p) (fun _ => rfl)⟩ ⟨_,dilation_xi R p⟩ ⟨_,dilation_lam R p⟩

theorem flow_order (i : Slot) {a : Index} (ha : a ∈ (flowPhi T S Y i).support) :
    rawWt p i ≤ raw p a := by
  rw [flowPhi_eq] at ha
  have h : Z ^ 1 ∣ δ (incFull T S Y i.1) := by
    rw [pow_one,← sub_add_cancel (incFull T S Y i.1) (incLin T S Y i.1),map_add,
      dilation_linear]
    exact dvd_add (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0))
      (dilation_remainder T S Y i.1)) (dvd_mul_right _ _)
  simpa only [one_mul,raw,rawWt] using order_of_factor _ _ _ h ha

theorem flow_first_order (i : Slot) {a : Index} (ha : a ∈ (flowPhi T S Y i).support)
    (hi : i.1 = false) : rawWt p i ≤ etaRaw p a := by
  rw [flowPhi_eq,hi] at ha
  have h : Z ^ 1 ∣ flowMap p (slotScale C (etaWt p)) (incFull T S Y false) := by
    simp only [pow_one,incFull,fullInc,Bool.false_eq_true,ite_false,shiftT,sub_sub_cancel_left,
      map_neg,map_mul,dilation_eta R p (etaWt p) (fun _ => rfl)]
    have nf (u v w : WX) : u ∣ -(v * (u * w)) := ⟨-(v*w), by ring⟩
    exact nf Z _ _
  simpa only [one_mul,etaRaw,rawWt] using order_of_factor _ _ _ h ha

theorem flow_lin_order (i : Slot) {a : Index}
    (ha : a ∈ ((incLin T S Y i.1).coeff i.2).support) :
    raw p a = rawWt p i := by
  apply exact_slot_order _ ha
  rw [← flowMap_coeff (p := p), dilation_linear, teich_coeff, flowMap_coeff]
  rfl

theorem flow_remainder_order (i : Slot) {a : Index}
    (ha : a ∈ ((incFull T S Y i.1 - incLin T S Y i.1).coeff i.2).support) :
    2 * rawWt p i ≤ raw p a :=
  order_of_factor _ _ _ (dilation_remainder T S Y i.1) ha

#print axioms flow_order
#print axioms flow_first_order
#print axioms flow_lin_order
#print axioms flow_remainder_order
end
end Buchi.S7
