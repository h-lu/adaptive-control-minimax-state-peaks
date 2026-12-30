module

public import PeakReview.Proofs.GenericFail

/-! An analytic estimate for the smaller first ambiguity and an unsaturated gain. -/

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

theorem Legal.trace (H : d.Legal first) : d.h+d.f ≤ d.cost first+1 := by
  cases first
  · have h : d.swap.Good := H
    change d.h+d.f ≤ 2-d.a+1
    have hh : d.h ≤ 1 := (abs_le.mp h.f).2
    have hf : d.f ≤ 1 := (abs_le.mp h.h₁).2
    linarith [H.widths.2.1]
  have h : d.Good := H
  change d.h+d.f ≤ 2-d.b+1
  linarith [(abs_le.mp h.h₁).2,(abs_le.mp h.f).2,h.b₁]

theorem Legal.cost (H : d.Legal first) : 1 ≤ d.cost first := by
  cases first
  · change 1 ≤ 2-d.a;linarith [H.widths.2.1]
  exact (show d.Good from H).c₀

theorem Legal.F_bound (H : d.Legal first) (hb : 0 < d.b) (hab : d.a ≤ d.b) :
    |d.F| ≤ d.c := by
  have ha := H.widths.1
  have hlo : 0 ≤ d.A := div_nonneg ha hb.le
  have hhi : d.A ≤ 1 := (div_le_one hb).mpr hab
  unfold F
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hlo]
  have hh := mul_le_of_le_one_left (abs_nonneg d.m) hhi
  cases first
  · have h : d.swap.Good := H
    have hf : |d.f| ≤ 1-d.b := h.h
    have hm : |d.m| ≤ 1 := h.e
    unfold c;linarith
  have h : d.Good := H
  have hm : |d.m| ≤ 1-d.b := h.m
  unfold c;linarith [h.f]

theorem Legal.noise_F (H : d.Legal first) (hb : 0 < d.b) (hab : d.a ≤ d.b) :
    |d.F*d.r+(d.a*d.w+d.b*d.y)| ≤ 2 := by
  obtain ⟨ha,ha₁,_,hb₁,hr⟩ := H.widths
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb.le]
  have hf := mul_le_mul_of_nonneg_right (H.F_bound hb hab) (abs_nonneg d.r)
  have h₀ := mul_le_mul_of_nonneg_right hr (show 0 ≤ 2-d.a-d.b by linarith)
  unfold c at hf
  cases first
  · have h : d.swap.Good := H
    have hw : |d.w| ≤ 1 := h.y
    have hy : |d.y| ≤ 1-|d.r| := by rw [←swap_r];exact h.w
    linarith [mul_le_mul_of_nonneg_left hw ha,mul_le_mul_of_nonneg_left hy hb.le,
      mul_le_mul_of_nonneg_right hab (abs_nonneg d.r)]
  have h : d.Good := H
  linarith [mul_le_mul_of_nonneg_left h.w ha,mul_le_mul_of_nonneg_left h.y hb.le]

theorem eliminate (d : Pair) (hb : d.b ≠ 0) (hl : l*d.Z = d.X) :
    d.g-l*d.s = d.F*d.s-l*(d.F*d.r+(d.a*d.w+d.b*d.y)) := by
  rw [d.split_g hb,show d.s = d.Bx*d.Z + d.F*d.r + (d.a*d.w+d.b*d.y) by
    unfold Bx F s X Y r
    rw [←d.balance_eq hb];ring]
  simp only [←hl];ring

theorem Legal.unclipped (H : d.Legal first) (hb : 0 < d.b) (hab : d.a ≤ d.b)
    (hl : l*d.Z = d.X) (hl₁ : |l| ≤ 1) : d.goal first l := by
  have hc : d.c ≤ d.cost first := by cases first <;> simp [Pair.cost,c];linarith
  rw [goal,d.eliminate hb.ne' hl]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,add_comm]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hl₁).trans (H.noise_F hb hab))
    (mul_le_mul_of_nonneg_right ((H.F_bound hb hab).trans hc) (abs_nonneg _))

