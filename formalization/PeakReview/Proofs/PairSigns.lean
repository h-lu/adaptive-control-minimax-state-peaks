module

public import PeakReview.Proofs.ProbeScalars

/-! Swapping coordinates and reversing signs in the scalar identities. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

@[simp] theorem flip_X (d : Pair) : d.flip.X = -d.X := by
  simp only [flip,X];ring
@[simp] theorem flip_Y (d : Pair) : d.flip.Y = -d.Y := by
  simp only [flip,Y];ring
@[simp] theorem flip_r (d : Pair) : d.flip.r = d.r := by
  rfl
@[simp] theorem flip_s (d : Pair) : d.flip.s = -d.s := by
  rw [s,flip_X,flip_Y]
  simp only [flip,s];ring
@[simp] theorem flip_g (d : Pair) : d.flip.g = d.g := by
  rw [g,flip_X,flip_Y]
  simp only [flip,g];ring
@[simp] theorem rev_X (d : Pair) : d.rev.X = -d.X := by
  simp only [rev,X];ring
@[simp] theorem rev_Y (d : Pair) : d.rev.Y = -d.Y := by
  simp only [rev,Y];ring
@[simp] theorem rev_r (d : Pair) : d.rev.r = -d.r := by
  simp only [rev,r];ring
@[simp] theorem rev_s (d : Pair) : d.rev.s = -d.s := by
  rw [s,rev_X,rev_Y]
  simp only [rev,s];ring
@[simp] theorem rev_g (d : Pair) : d.rev.g = -d.g := by
  rw [g,rev_X,rev_Y]
  simp only [rev,g];ring
@[simp] theorem swap_X (d : Pair) : d.swap.X = d.Y := by
  simp only [swap,X,Y];ring
@[simp] theorem swap_Y (d : Pair) : d.swap.Y = d.X := by
  simp only [swap,Y,X];ring
@[simp] theorem swap_r (d : Pair) : d.swap.r = d.r := by
  simp only [swap,r];ring
@[simp] theorem swap_s (d : Pair) : d.swap.s = d.s := by
  rw [s,swap_X,swap_Y]
  simp only [swap,s];ring
@[simp] theorem swap_g (d : Pair) : d.swap.g = d.g := by
  rw [g,swap_X,swap_Y]
  simp only [swap,g];ring
@[simp] theorem swap_L (d : Pair) : d.swap.L = d.L := by
  rw [L,swap_r]
  simp only [swap,L];ring
theorem Good.flip (h : d.Good) : d.flip.Good := by
  refine ⟨h.a,h.b,?_,?_,?_,?_,?_,?_⟩
  · exact (abs_neg _).le.trans h.h
  · exact (abs_neg _).le.trans h.m
  · exact (abs_neg _).le.trans h.e
  · exact (abs_neg _).le.trans h.f
  · rw [flip_r];exact (abs_neg _).le.trans h.w
  exact (abs_neg _).le.trans h.y

theorem Good.rev (h : d.Good) : d.rev.Good := by
  refine ⟨h.a,h.b,h.h,h.m,h.e,h.f,?_,?_⟩
  · rw [rev_r,abs_neg]
    change |-d.w| ≤ _
    rw [abs_neg];exact h.w
  change |-d.y| ≤ _
  rw [abs_neg];exact h.y

theorem Legal.flip (h : d.Legal first) : d.flip.Legal first := by
  cases first
  · exact Good.flip (d := d.swap) h
  exact Good.flip (d := d) h

theorem Legal.rev (h : d.Legal first) : d.rev.Legal first := by
  cases first
  · exact Good.rev (d := d.swap) h
  exact Good.rev (d := d) h

theorem clip_neg (a : ℝ) : clip (-a) = -clip a := by
  unfold clip
  rcases le_total a (-1) with h|h
  · rw [min_eq_left (by linarith),max_eq_right (by norm_num),min_eq_right (by linarith),
      max_eq_left h,neg_neg]
  rcases le_total a 1 with h'|h'
  · rw [min_eq_right (by linarith),min_eq_right h',max_eq_right h,max_eq_right (by linarith)]
  rw [min_eq_left h',max_eq_right (by norm_num : (-1:ℝ) ≤ 1),min_eq_right (by linarith),
    max_eq_left (by linarith)]

theorem flip_goal : d.flip.goal first (-l) ↔ d.goal first l := by
  rw [goal,flip_g,flip_s,neg_mul_neg,abs_neg];rfl

theorem rev_goal : d.rev.goal first l ↔ d.goal first l := by
  rw [goal,rev_g,rev_s,mul_neg,←neg_sub',abs_neg,abs_neg];rfl

