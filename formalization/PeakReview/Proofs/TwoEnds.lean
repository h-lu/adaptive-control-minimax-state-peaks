module

public import PeakReview.Proofs.Quadratic

/-! The capped reciprocal maximum is attained at the projected kink or the upper endpoint. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Boxes

variable {a b c g l u x y v z : ℝ}

def term (x y v z : ℝ) := z*x+y/max 1 (z+v)

theorem right_term (ha : 1 ≤ a+v) (hb : 1 ≤ b+v)
    (h : 0 ≤ (b-a)*(x*(a+v)*(b+v)-y)) : term x y v a ≤ term x y v b := by
  have ha' : 0 < a+v := by linarith
  have hb' : 0 < b+v := by linarith
  rw [term,term,max_eq_right ha,max_eq_right hb]
  field_simp
  linarith only [h]

theorem term_bound (hx : 0 ≤ x) (hz : l ≤ z) (hg : z ≤ g) :
    term x y v z ≤ max (term x y v (max l (min g (1-v)))) (term x y v g) := by
  rcases le_total g (1-v) with ht|ht
  · apply le_max_of_le_right
    rw [term,term,max_eq_left (by linarith : z+v ≤ 1),max_eq_left (by linarith : g+v ≤ 1)]
    exact add_le_add (mul_le_mul_of_nonneg_right hg hx) le_rfl
  rw [min_eq_right ht]
  let a := max l (1-v)
  have ha : 1 ≤ a+v := by linarith [show 1-v ≤ a from le_max_right _ _]
  rcases le_total z (1-v) with hs|hs
  · apply le_max_of_le_left
    rw [max_eq_right (hz.trans hs),term,term,max_eq_left (by linarith : z+v ≤ 1),
      max_eq_left (by linarith : 1-v+v ≤ 1)]
    exact add_le_add (mul_le_mul_of_nonneg_right hs hx) le_rfl
  have haz : a ≤ z := max_le hz hs
  have hz' : 1 ≤ z+v := by linarith
  rcases le_total y (x*(z+v)*(g+v)) with hh|hh
  · exact le_max_of_le_right (right_term hz' (by linarith)
      (mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hh)))
  have hh' := (mul_le_mul_of_nonneg_left (show a+v ≤ g+v by linarith)
    (mul_nonneg hx (by linarith : 0 ≤ z+v))).trans hh
  exact le_max_of_le_left (right_term hz' ha (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr haz) (sub_nonpos.mpr hh')))

theorem greatest_term (hx : 0 ≤ x) (hl : l ≤ g) (y v c : ℝ) :
    IsGreatest ((fun z => min c (term x y v z)) '' Set.Icc l g)
      (min c (max (term x y v (max l (min g (1-v)))) (term x y v g))) := by
  constructor
  · rcases max_choice (term x y v (max l (min g (1-v)))) (term x y v g) with h|h
    · rw [h]
      exact ⟨_,⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩,rfl⟩
    rw [h]
    exact ⟨_,⟨hl,le_rfl⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact min_le_min le_rfl (term_bound hx hz.1 hz.2)

theorem twoCandidates : Claim.twoCandidates := by
  intro x y l g v c hx _ _ hl _
  unfold twoEnds
  push_cast
  exact greatest_term (Rat.cast_nonneg.mpr hx) (Rat.cast_le.mpr hl) _ _ _

