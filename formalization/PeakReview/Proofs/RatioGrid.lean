module

public import PeakReview.Proofs.DetGrid

/-! Directed quotients with signed numerators and positive denominators. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

theorem ratio_low (hd : 0 < d) (hy : magIn N Y t) (hl : 0 < Y.lo)
    (hp : (k:ℝ) ≤ a*(d*(N*t))) :
    ((k / (d * if 0 ≤ k then Y.hi else Y.lo) : ℤ):ℝ) ≤ a := by
  have hd₀ := mul_pos (num hd) (num hl)
  have hd₁ := mul_le_mul_of_nonneg_left hy.2.1 (num hd).le
  have hd₂ := mul_le_mul_of_nonneg_left hy.2.2 (num hd).le
  have ht := hd₀.trans_le hd₁
  split
  · next hk =>
    apply floor (mul_pos hd (hl.trans_le (bounds hy.2)))
    rw [Int.cast_mul]
    exact hp.trans (mul_le_mul_of_nonneg_left hd₂
      (nonneg_of_mul_nonneg_left ((nonneg hk).trans hp) ht))
  next hk =>
    apply floor (mul_pos hd hl)
    rw [Int.cast_mul]
    rcases le_total a 0 with ha|ha
    · exact hp.trans (mul_le_mul_of_nonpos_left hd₁ ha)
    exact (Int.cast_nonpos.mpr (le_of_not_ge hk)).trans (mul_nonneg ha hd₀.le)

theorem ratio_high (hd : 0 < d) (hy : magIn N Y t) (hl : 0 < Y.lo)
    (hp : a*(d*(N*t)) ≤ (k:ℝ)) :
    a ≤ (roundUp k (d * if 0 ≤ k then Y.lo else Y.hi) : ℝ) := by
  have hd₀ := mul_pos (num hd) (num hl)
  have hd₁ := mul_le_mul_of_nonneg_left hy.2.1 (num hd).le
  have hd₂ := mul_le_mul_of_nonneg_left hy.2.2 (num hd).le
  have ht := hd₀.trans_le hd₁
  split
  · next hk =>
    apply ceil (mul_pos hd hl)
    rw [Int.cast_mul]
    rcases le_total a 0 with ha|ha
    · exact (mul_nonpos_of_nonpos_of_nonneg ha hd₀.le).trans (nonneg hk)
    exact (mul_le_mul_of_nonneg_left hd₁ ha).trans hp
  next hk =>
    apply ceil (mul_pos hd (hl.trans_le (bounds hy.2)))
    rw [Int.cast_mul]
    have hn := hp.trans (Int.cast_nonpos.mpr (le_of_not_ge hk))
    exact (mul_le_mul_of_nonpos_left hd₂ (nonpos_of_mul_nonpos_left hn ht)).trans hp

theorem prod_low (h : magIn N X s) (hl : (l:ℝ) ≤ a) :
    ((l * if 0 ≤ l then X.lo else X.hi : ℤ):ℝ) ≤ a*(N*s) := by
  rw [Int.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (mult0 h))
  split
  · next hp => exact mul_le_mul_of_nonneg_left h.2.1 (nonneg hp)
  next hp => exact mul_le_mul_of_nonpos_left h.2.2 (Int.cast_nonpos.mpr (le_of_not_ge hp))

theorem prod_high (h : magIn N X s) (hu : a ≤ (u:ℝ)) :
    a*(N*s) ≤ ((u * if 0 ≤ u then X.hi else X.lo : ℤ):ℝ) := by
  rw [Int.cast_mul]
  refine (mul_le_mul_of_nonneg_right hu (mult0 h)).trans ?_
  split
  · next hp => exact mul_le_mul_of_nonneg_left h.2.2 (nonneg hp)
  next hp => exact mul_le_mul_of_nonpos_left h.2.1 (Int.cast_nonpos.mpr (le_of_not_ge hp))

