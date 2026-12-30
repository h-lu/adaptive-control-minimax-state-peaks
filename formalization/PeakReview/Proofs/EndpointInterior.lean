module

public import PeakReview.Proofs.EndpointRegion

/-! Strict witnesses for the ordered affine endpoint pieces, including the split at zero. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot
open Poly

variable {c : PivotCase} {ep : EndCase} {x : Vec 4} {a b u p k r : ℝ}

theorem strip_open {s y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) (hu : 0 < u ∧ u < 1)
    (h : 0 ≤ u-s*y ∧ 0 ≤ s*y) :
    ∃ v : ℝ, (0 < v ∧ v < 1) ∧ 0 < v-s*y ∧ 0 < s*y :=
  ⟨(u+1)/2,⟨by linarith,by linarith⟩,by linarith,h.2.lt_of_ne (mul_ne_zero hs hy).symm⟩

theorem one_open (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hu : 0 < u)
    {s t : ℤ} (hs : s = -1 ∨ s = 1)
    (h : 0 ≤ a+b-s*u ∧ 0 ≤ b+s*u-a ∧ (t ≠ 0 → 0 ≤ (t:ℝ)*(s*u-a))) :
    ∃ v : ℝ, (0 < v ∧ v < 1) ∧ 0 < a+b-s*v ∧ 0 < b+s*v-a ∧
      (t ≠ 0 → 0 < (t:ℝ)*(s*v-a)) := by
  rcases hs with rfl|rfl
  · simp only [Int.cast_neg,Int.cast_one,neg_one_mul] at *
    refine ⟨u/2,⟨by linarith,?_⟩,by linarith,by linarith,?_⟩
    · exact lt_of_le_of_lt (show u/2 ≤ b by linarith) (by linarith)
    intro ht
    have ht' : (t:ℝ) < 0 := lt_of_le_of_ne
      (nonpos_of_mul_nonneg_left (h.2.2 ht) (by linarith)) (by exact_mod_cast ht)
    exact mul_pos_of_neg_of_neg ht' (by linarith)
  simp only [Int.cast_one,one_mul]
  rcases lt_or_ge 0 (t:ℝ) with ht|ht
  · let δ := min (1-a) b / 2
    have hd : 0 < δ := half_pos (lt_min (by linarith) hb.1)
    have h₁ := min_le_left (1-a) b
    have h₂ := min_le_right (1-a) b
    refine ⟨a+δ,⟨by linarith,?_⟩,?_,by linarith,fun _ => mul_pos ht (by linarith)⟩ <;>
      unfold δ <;> linarith
  let δ := min a b / 2
  have hd : 0 < δ := half_pos (lt_min ha.1 hb.1)
  have h₁ := min_le_left a b
  have h₂ := min_le_right a b
  refine ⟨a-δ,⟨?_,by linarith⟩,by linarith,?_,fun hn =>
    mul_pos_of_neg_of_neg (ht.lt_of_ne (by exact_mod_cast hn)) (by linarith)⟩ <;>
    unfold δ <;> linarith

theorem test_open (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hu : 0 < u ∧ u < 1) (hne : a ≠ b) (hs : ep.sig = -1 ∨ ep.sig = 1)
    (h : test (0 ≤ ·) ep a b u) :
    ∃ v : ℝ, (0 < v ∧ v < 1) ∧ test (0 < ·) ep a b v := by
  have hs' : (ep.sig:ℝ) ≠ 0 := by rcases hs with h|h <;> rw [h] <;> norm_num
  rcases ep with ⟨s,l,t⟩
  cases l <;> dsimp only [test] at *
  · exact ⟨u,hu,sub_pos.mpr ((sub_nonneg.mp h).lt_of_ne hne)⟩
  · exact one_open ha hb hu.1 hs h
  · exact strip_open hs' (add_pos ha.1 hb.1).ne' hu h
  · exact strip_open hs' (sub_ne_zero.mpr hne) hu h
  exact strip_open hs' ha.1.ne' hu h

