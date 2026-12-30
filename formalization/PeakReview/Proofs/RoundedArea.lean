module

public import PeakReview.Proofs.InputRows

/-! Determinant error under product rounding, sign changes, subtraction and intersection. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


variable {w t₀ : ℝ}

/-- One-sided errors at both endpoints. The ideal value may be outside the
clipped interval, so the reversed comparisons are deliberately absent. -/
structure Near (I : ZI) (w x δ : ℝ) : Prop where
  lo : x ≤ w*I.lo + δ
  hi : w*I.hi ≤ x + δ

theorem area_unit (hR : 524288 ≤ R) (hS : 524288 ≤ S) :
    M₀/(R*S) ≤ 1/262144 := by
  have hl := mul_le_mul hR hS (by norm_num : (0:ℝ) ≤ 524288)
    ((by norm_num : (0:ℝ) ≤ 524288).trans hR)
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem small_product (hR : 0 < R) (hS : 0 < S)
    (hx : Axis I R p) (hy : Axis K S q) :
    p*q ≤ (I.lo:ℝ)*K.lo/(R*S)+(p+q)/10000 ∧ (I.hi:ℝ)*K.hi/(R*S) ≤ p*q := by
  rw [← div_mul_div_comm,← div_mul_div_comm]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hx.low (hy.p0 hS)
    have h₂ := mul_le_mul_of_nonneg_left hy.low (hx.lo0 hR)
    linarith only [h₁,h₂,hx.upper hR]
  exact mul_le_mul hx.high hy.high (hy.hi0 hS) (hx.p0 hR)

def areaProd (I K : ZI) := ZI.mk (I.lo*K.lo/N₀) (roundUp (I.hi*K.hi) N₀)

theorem near_product (hR : 524288 ≤ R) (hS : 524288 ≤ S)
    (hx : Axis I R p) (hy : Axis K S q) :
    Near (areaProd I K) (M₀/(R*S)) (p*q) ((p+q)/10000+1/262144) := by
  have hr : 0 < R := by linarith
  have hs : 0 < S := by linarith
  have hw : 0 ≤ M₀/(R*S) := by positivity
  obtain ⟨hl,hu⟩ := small_product hr hs hx hy
  have hlo := mul_le_mul_of_nonneg_left (downScale (I.lo*K.lo)) hw
  have hhi := mul_le_mul_of_nonneg_left (upScale (I.hi*K.hi)) hw
  rw [Int.cast_mul] at hlo hhi
  have he (a b : ℝ) : M₀/(R*S)*(a*b/M₀) = a*b/(R*S) := by ring
  rw [he] at hlo
  rw [mul_add,he] at hhi
  constructor <;> dsimp only [areaProd]
  · linarith only [hl,hlo,area_unit hR hS]
  linarith only [hu,hhi,area_unit hR hS,hx.p0 hr,hy.p0 hs]

def oriented (pos : Bool) (x : ℝ) := if pos then x else -x

theorem Near.signed (h : Near I w p r) (pos : Bool) :
    Near (signedI pos I) w (oriented pos p) r := by
  cases pos
  · simp only [signedI,oriented,Bool.false_eq_true,ite_false]
    constructor <;> simp only [negI,Int.cast_neg] <;> linarith only [h.hi,h.lo]
  exact h

theorem Near.sub (h : Near I w p r) (g : Near K w q s) :
    Near (minusI I K) w (p-q) (r+s) := by
  constructor <;> simp only [minusI,Int.cast_sub] <;> linarith only [h.lo,h.hi,g.lo,g.hi]

theorem Near.cut (h : Near I w p r) (hw : 0 ≤ w) (hc : Mesh.sub I K) :
    Near K w p r :=
  ⟨h.lo.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hc.1) hw) r),
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hc.2) hw).trans h.hi⟩

theorem Near.absolute (h : Near I w p r) (hw : 0 ≤ w) : Near (absI I) w |p| r := by
  constructor
  · have hp : I.lo ≤ (absI I).lo := (le_max_left ..).trans (le_max_right ..)
    have hn : -I.hi ≤ (absI I).lo := (le_max_right ..).trans (le_max_right ..)
    have h₁ := mul_le_mul_of_nonneg_left (Int.cast_le.mpr hp) hw
    have h₂ := mul_le_mul_of_nonneg_left (Int.cast_le.mpr hn) hw
    rw [Int.cast_neg] at h₂
    rw [abs_le]
    constructor <;> linarith only [h.lo,h.hi,h₁,h₂]
  rw [absI,Int.cast_max,Int.cast_neg,mul_max_of_nonneg _ _ hw]
  exact max_le (by linarith only [h.lo,neg_le_abs p]) (by linarith only [h.hi,le_abs_self p])

theorem Near.widen (h : Near I w p r) (hh : r ≤ s) : Near I w p s :=
  ⟨h.lo.trans (by gcongr),h.hi.trans (by gcongr)⟩

