module

public import PeakReview.Proofs.SignedExcess

/-! At negative saturation the first-row positive-projection defect is convex in h. -/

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

def sat (d : Pair) := d.h+d.f+1-d.c
def payoff (d : Pair) := d.sat*d.s-d.L

def moveH (d : Pair) (u : ℝ) : Pair := {d with h := d.h+u}
def moveE (d : Pair) (u : ℝ) : Pair := {d with e := d.e+u}

theorem h_X (d : Pair) (u) : (d.moveH u).X = d.X+u*d.Z := by simp only [X,moveH];ring
theorem h_s (d : Pair) (u) : (d.moveH u).s = d.s+u*d.a*d.Z := by
  rw [s,h_X];simp only [moveH,s,Y];ring
theorem e_s (d : Pair) (u) : (d.moveE u).s = d.s+u*d.b*d.Z := by
  simp only [moveE,s,X,Y];ring

theorem h_expand (d : Pair) (u) : (d.moveH u).payoff = d.payoff +
    u*(d.s+d.sat*d.a*d.Z-(d.f*d.r+d.b*d.y))+d.a*d.Z*u^2 := by
  rw [payoff,h_s]
  simp only [payoff,sat,moveH,c,L,r];ring

theorem e_expand (d : Pair) (u) : (d.moveE u).payoff = d.payoff +
    u*(d.b*d.X+d.Z*(d.a*d.m+d.b*(d.f+1-d.c))) := by
  rw [payoff,e_s]
  simp only [payoff,sat,moveE,c,L,r,X];ring

theorem Good.h_change (H : d.Good) {u : ℝ} (h : |d.h+u| ≤ 1-d.a) : (d.moveH u).Good :=
  ⟨H.a,H.b,h,H.m,H.e,H.f,H.w,H.y⟩
theorem Good.e_change (H : d.Good) {u : ℝ} (h : |d.e+u| ≤ 1) : (d.moveE u).Good :=
  ⟨H.a,H.b,H.h,H.m,h,H.f,H.w,H.y⟩

theorem Good.s_zero (H : d.Good) (h : 2 < d.payoff) (hs : d.s = 0) : False := by
  rw [payoff,hs,mul_zero] at h
  linarith [(abs_le.mp H.det₂).1]

structure Saturated (d : Pair) : Prop extends d.Good where
  a_pos : 0 < d.a
  order : d.a ≤ d.b
  Z : 1 ≤ d.Z
  t : |d.t| ≤ d.Z
  X : d.X ≤ -d.Z
  s : 0 < d.s
  large : 2 < d.payoff

namespace Saturated

theorem sat_pos (H : d.Saturated) : 0 < d.sat := by
  have h := H.large
  rw [payoff] at h
  exact pos_of_mul_pos_left (by linarith [(abs_le.mp H.toGood.det₂).1] : 0 < d.sat*d.s) H.s.le

theorem h_up (H : d.Saturated) : -d.Z-d.X ≤ (1-d.a-d.h)*d.Z := by
  have h₁ := (neg_le_abs (d.m*d.t)).trans
    ((abs_mul ..).le.trans (mul_le_mul H.m H.t (abs_nonneg _) H.toGood.E₀))
  have h₂ := (neg_le_abs d.w).trans H.toGood.w₁
  have h₃ := mul_le_mul_of_nonneg_right H.order (zero_le_one.trans H.Z)
  unfold E at h₁
  unfold Pair.X
  linarith [H.Z]

theorem h_down (H : d.Saturated) (hx : d.X < -d.Z) {v : ℝ} (hv : v ≤ 0) :
    2 < (d.moveH v).payoff := by
  let u := (-d.Z-d.X)/d.Z
  have hz := zero_lt_one.trans_le H.Z
  have hu : 0 < u := div_pos (sub_pos.mpr hx) hz
  have hu' : u ≤ 1-d.a-d.h := (div_le_iff₀ hz).mpr H.h_up
  have h : (d.moveH u).Good := H.toGood.h_change
    (abs_le.mpr ⟨by linarith [(abs_le.mp H.h).1],by linarith⟩)
  have hy : (d.moveH u).X = -d.Z := by
    rw [h_X,div_mul_cancel₀ _ hz.ne'];ring
  have hs : 0 < (d.moveH u).s := by
    rw [h_s];exact add_pos H.s (mul_pos (mul_pos hu H.a_pos) hz)
  have he := Legal.unclipped (d := d.moveH u) (first := true) h (H.a_pos.trans_le H.order) H.order
    (l := -1) (by rw [hy,neg_one_mul];rfl) (by norm_num)
  have hh : (d.moveH u).payoff ≤ 2 := by
    rw [goal,abs_of_pos hs,(d.moveH u).identity] at he
    have he' := (abs_le.mp he).2
    rw [payoff,sat]
    change _ ≤ 2+(d.moveH u).c*(d.moveH u).s at he'
    linarith
  rw [h_expand] at hh ⊢
  have hq (w : ℝ) := mul_nonneg (mul_nonneg H.a hz.le) (sq_nonneg w)
  have hneg : d.s+d.sat*d.a*d.Z-(d.f*d.r+d.b*d.y) < 0 := by
    apply neg_of_mul_neg_right _ hu.le
    linarith [H.large,hq u]
  linarith [H.large,hq v,mul_nonneg_of_nonpos_of_nonpos hv hneg.le]

