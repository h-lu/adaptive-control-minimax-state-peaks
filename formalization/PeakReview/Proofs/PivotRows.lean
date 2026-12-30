module

public import PeakReview.Proofs.PivotScore

/-! An oriented violation implies a negative table margin for the selected sign and order. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot

open Scalar Scalar.Pair

variable {d : Pair} {c : PivotCase} {side : ℤ} {ep : EndCase} {p k a b r u : ℝ}

theorem positive (H : d.Crosses c.first) (hs : 0 < d.s) (hc : c.plus = true)
    (hj : proj c 1 d.b ≤ 0) (ha : ang c d.b |d.r| = 0) :
    score c 1 d (1/d.Z) (d.t/d.Z) < 0 := by
  rw [score_at _ _ _ H.zp,signL,hc,ite_eq_left rfl,ha,zero_mul]
  linarith [H.pos_gap hs,rate_ge H,mul_nonpos_of_nonpos_of_nonneg hj (div_pos hs H.zp).le]

theorem first_row (H : d.Crosses true) : ∃ c side, Failed d c side := by
  rcases H.signs with h|h
  · refine ⟨.onePlusL,1,uncut (by decide) H H.first_large.le ?_⟩
    exact positive H h.1 rfl (by change (-1:ℝ) ≤ 0;norm_num) rfl
  refine ⟨.oneMinusL,1,uncut (by decide) H H.first_large.le ?_⟩
  rw [score_at _ _ _ H.zp]
  simp only [signL,PivotCase.plus,proj,ang,reduceCtorEq,Bool.false_eq_true,ite_false]
  have h₁ := rate_ge (c := .oneMinusL) H
  change d.excessAt true ≤ rate d .oneMinusL at h₁
  linarith [H.neg_gap h.1]

theorem second_plus (H : d.Crosses false) (hs : 0 < d.s) : ∃ c side, Failed d c side := by
  rcases le_total d.a d.b with h|h
  · refine ⟨.twoPlusS,1,uncut (by decide) H h ?_⟩
    exact positive H hs rfl (by change (-2:ℝ) ≤ 0;norm_num) rfl
  refine ⟨.twoPlusL,1,uncut (by decide) H h ?_⟩
  exact positive H hs rfl (by change (-2:ℝ) ≤ 0;norm_num) rfl

theorem second_long (H : d.Crosses false) (hs : d.s < 0) (hab : d.b ≤ d.a) :
    Failed d .twoMinusL 1 := by
  refine uncut (by decide) H hab ?_
  have hb : 0 ≤ d.b*(1-|d.r|) := mul_nonneg H.b.1.le (sub_nonneg.mpr H.u.2.le)
  have hb' : d.b*(1-|d.r|) ≤ 2 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr H.u.2.le) H.b.2.le).trans
      (by linarith [abs_nonneg d.r])
  have h₁ := H.neg_gap hs
  rw [score_at _ _ _ H.zp]
  simp only [signL,PivotCase.plus,proj,ang,ite_true,Bool.false_eq_true,ite_false,rate,
    PivotCase.first]
  rw [excessAt,clip,min_eq_right H.angle.le] at h₁
  rcases le_total (-1) (d.X/d.Z) with h|h
  · rw [max_eq_right h] at h₁
    linarith [mul_nonneg hb (show 0 ≤ 1+d.X/d.Z by linarith)]
  rw [max_eq_left h] at h₁
  linarith [mul_le_mul_of_nonpos_right hb' (show 1+d.X/d.Z ≤ 0 by linarith)]

theorem special_bounds (H : d.Crosses false) (hab : d.a ≤ d.b) :
    d.b-d.a ≤ d.h ∧ d.m*d.t < 0 ∧ d.w ≤ 0 := by
  have h : d.swap.Good := H.legal
  obtain ⟨hx,he⟩ := H.saturated hab
  have hh := H.hot
  rw [excessAt,he] at hh
  change 0 < d.h+d.f- -1-(2-d.a) at hh
  have hf : d.f ≤ 1-d.b := (abs_le.mp h.h).2
  have hp : 0 < d.h := by linarith
  have hm : -(d.m*d.t) ≤ d.Z := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg d.t) (show |d.m| ≤ 1 from h.e)).trans H.t
  unfold X at hx
  have hw : -1 ≤ d.w := (abs_le.mp h.y).1
  have hh' := mul_pos hp H.zp
  exact ⟨by linarith,by linarith [H.Z],by linarith⟩

