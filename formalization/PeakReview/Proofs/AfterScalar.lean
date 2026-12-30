module

public import PeakReview.Proofs.FireBound

/-! The post-correction inequality for the remaining wide row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace After

variable {U V Y T' : ℝ}

theorem line_end (hq : q ≤ 203/250) :
    (q+12/5)/2+12/5*q ≤ 2+2*q := by linarith

theorem above (hq : 3/4 ≤ q) (hq' : q ≤ 203/250) (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (hb : b ≤ e) (hb₀ : 0 ≤ b) (hs : 0 ≤ s) (hf : f ≤ 1)
    (ht : e*t ≤ 12/5) (hv : e*V ≤ 12/5*q)
    (hu : U ≤ q+f*s+e*t-2*max (a*s) (b*t)) :
    a*U+b*V ≤ 2+2*q := by
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ a by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs hf) (show 0 ≤ a by linarith)
  have h₃ : a*U+b*V ≤ a*(q+e*t)+b*(V-(2*a-1)*t) := by
    linarith only [h₁,h₂,le_max_left (a*s) (b*t),mul_le_mul_of_nonneg_left
      (le_max_right (a*s) (b*t)) (show 0 ≤ 2*a-1 by linarith)]
  rcases le_total V ((2*a-1)*t) with he|he
  · linarith only [h₃,mul_nonpos_of_nonneg_of_nonpos hb₀ (sub_nonpos.mpr he),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ a by linarith),
      mul_le_of_le_one_left (show 0 ≤ q+12/5 by linarith) ha',hq]
  linarith only [h₃,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha'),hv,line_end hq',
    mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 12/5-q by linarith)]

theorem below (hq : 3/4 ≤ q) (hq' : q ≤ 203/250)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hb : b ≤ e) (hs : 0 ≤ s) (hf : f ≤ 1)
    (hV : 0 ≤ V) (ht : e*t ≤ 12/5) (hv : e*V ≤ 12/5*q)
    (hh : f*s+e*t ≤ T') (hT : T' ≤ 14/3)
    (hu : U ≤ q+f*s+e*t-2*max (a*s) (b*t)) :
    a*U+b*V ≤ 2+2*q := by
  have h₁ : U ≤ q+T'-2*a*(T'-12/5) := by
    linarith only [hu,le_max_left (a*s) (b*t),
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs hf) ha,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-2*a by linarith),
      mul_le_mul_of_nonneg_left ht ha]
  have h₂ : 0 ≤ q+T'-(1+2*a)*(T'-12/5) := by
    linarith only [hq,mul_le_mul_of_nonneg_left hT ha,ha',ha]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_nonneg h₂ (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_right hb hV,hv,line_end hq']

