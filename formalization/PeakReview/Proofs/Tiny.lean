module

public import PeakReview.Proofs.OppositeLoss

/-! Bounds near the full-width corner in the nonnegative-slope regime. -/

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

def leftTerm (p : Trial) :=
  p.a*(3/4+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.e*p.v))

theorem Data.left₁ (h : Data p) :
    leftTerm p ≤ p.a*(3/4+p.f*p.s-p.e*p.v) := by
  unfold leftTerm
  apply mul_le_mul_of_nonneg_left _ h.a0
  linarith only [le_max_right (p.a*p.s) (p.e*p.v)]

theorem Data.left₂ (h : Data p) : leftTerm p ≤ p.a*(3/4+(p.f-p.a)*p.s) := by
  unfold leftTerm
  apply mul_le_mul_of_nonneg_left _ h.a0
  linarith only [le_max_right (p.a*p.s) (p.e*p.v),le_max_left (p.a*p.s) (p.e*p.v)]

theorem Data.left₃ (h : Data p) :
    leftTerm p ≤ p.a*(3/4+p.f*p.s+p.e*p.v-2*p.a*p.s) := by
  unfold leftTerm
  apply mul_le_mul_of_nonneg_left _ h.a0
  linarith only [le_max_left (p.a*p.s) (p.e*p.v)]

theorem Data.high_small (h : Data p) (hs : p.s ≤ 1) (hy : p.e*p.v ≤ 3/4+p.f*p.s) :
    p.htest := by
  have hr : p.r ≤ p.s+p.v := by have hh := h.slack0;unfold slack at hh;linarith
  change leftTerm p+p.e*(3/4+p.r) ≤ 7/2
  linarith only [h.left₁,mul_le_of_le_one_left (sub_nonneg.mpr hy) h.a1,
    mul_le_mul_of_nonneg_left hr h.e01.1,mul_le_of_le_one_left (s0 p) h.f01.2,
    mul_le_of_le_one_left (s0 p) h.e01.2,hs,h.e01.2]

theorem Data.low_v (h : Data p) (hs : p.s ≤ 1011/1000) (hv : p.v ≤ 3/4) : p.htest := by
  have hr : p.r ≤ p.s+p.v := by have hh := h.slack0;unfold slack at hh;linarith
  have h₁ : leftTerm p ≤ 96/125 := by
    have he := mul_le_mul (sub_le_sub h.f01.2 (le_refl p.a)) hs (s0 p) (sub_nonneg.mpr h.a1)
    linarith only [h.left₂,mul_le_mul_of_nonneg_left he h.a0,sq_nonneg (2022*p.a-1761)]
  change leftTerm p+p.e*(3/4+p.r) ≤ 7/2
  linarith only [hr,hs,hv,h₁,mul_le_of_le_one_left
    (show 0 ≤ 3/4+p.r by linarith [h.support.1]) h.e01.2]

structure Tiny (p : Trial) : Prop where
  d : Data p
  fs : 249/250 ≤ p.f
  es : 249/250 ≤ p.e
  large : 1 < p.s

def μ (p : Trial) := (p.s-1)/decay p.f p.e

theorem Tiny.half (h : Tiny p) : 1/2 ≤ p.e := by linarith [h.es]

theorem Tiny.gap (h : Tiny p) :
    0 < decay p.f p.e ∧ decay p.f p.e ≤ (1-p.f)+(201/200)*(1-p.e) ∧
    decay p.f p.e ≤ 81/10000 := by
  have he : 0 < p.e := by linarith [h.es]
  have hv : 1/p.e ≤ 1+201/200*(1-p.e) := by
    rw [div_le_iff₀ he]
    linarith only [mul_nonneg (show 0 ≤ 201/200*p.e-1 by linarith [h.es])
      (sub_nonneg.mpr h.d.e01.2)]
  refine ⟨(h.d.motion h.half h.large).1,?_,?_⟩ <;>
    unfold decay <;> linarith [h.fs,h.es]

theorem Tiny.slight (h : Tiny p) :
    p.s ≤ 1+4/3*decay p.f p.e ∧ p.m ≤ 4/3*(1+4/3*decay p.f p.e) := by
  have he := h.d.tight h.half h.d.top le_rfl
  rw [phi_linear (by linarith [h.gap.2.2] : 4/3*decay p.f p.e ≤ 1)] at he
  exact he

theorem Tiny.size_s (h : Tiny p) : p.s ≤ 1011/1000 := by
  linarith [h.slight.1,h.gap.2.2]

theorem Tiny.size_m (h : Tiny p) : p.m ≤ 27/20 := by
  linarith [h.slight.2,h.gap.2.2]

theorem Tiny.size_n (h : Tiny p) : p.nMag ≤ 137/100 := by
  linarith only [h.d.before.2.1,h.d.Lsum,h.size_m,h.large,
    mul_le_mul_of_nonneg_right h.es (n0 p)]

theorem Tiny.rates (h : Tiny p) :
    0 < μ p ∧ μ p ≤ p.m ∧ μ p ≤ 4/3 ∧ μ p*decay p.f p.e=p.s-1 := by
  rw [μ]
  exact ⟨div_pos (sub_pos.mpr h.large) h.gap.1,(h.d.motion h.half h.large).2.2,
    (div_le_iff₀ h.gap.1).mpr (by linarith [h.slight.1]),div_mul_cancel₀ _ h.gap.1.ne'⟩

