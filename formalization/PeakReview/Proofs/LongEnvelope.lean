module

public import PeakReview.Proofs.ShortNegative

/-! Polynomial upper envelopes after eliminating the signed projection in the long range. -/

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

variable {a b u : ℝ}

def env (a b u : ℝ) :=
  (b+(1-u)*a)*(1-a)+a*(1-b)*(1+(1-u))+
  (1/2)*((1-u)*(a*(1-u)+b+1/2)+b-a)+(1-b)*u

theorem env_mono (ha : a ≤ 1/2) (hu : u ≤ 1/2) : Monotone (fun b => env a b u) := by
  have hh : 0 ≤ 4-6*a+(2*a-3)*u := by
    linarith [mul_le_mul_of_nonpos_left hu (by linarith : 2*a-3 ≤ 0)]
  intro x y h
  unfold env
  linarith [mul_nonneg (sub_nonneg.mpr h) hh]

theorem env_pos (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (h : b ≤ 2*a-u) : env a b u + (1-a+(1-u)/2)*u ≤ 2 := by
  let x := 1-2*a
  have hx : x ≤ 1 := by unfold x;linarith
  have hh : 0 ≤ 1-3*u/4-(1/2+u/4)*x := by
    linarith [mul_le_of_le_one_right (show 0 ≤ 1/2+u/4 by linarith) hx]
  have h₁ := mul_nonneg (show 0 ≤ 7-3*u by linarith) (sq_nonneg x)
  have h₂ := mul_nonneg hu hh
  apply le_trans (add_le_add_left (env_mono ha' hu' h) _)
  unfold x at h₁ h₂
  unfold env
  linarith

theorem env_neg (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hb : b ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (h : b ≤ 2*a+u) : env a b u ≤ 2 := by
  rcases le_total (2*a+u) 1 with hl|hl
  · let x := 1-2*a-u
    have hx : 0 ≤ x := by unfold x;linarith
    have hh : 0 ≤ 1-u/2+(1/2-3*u/4)*x := by
      linarith [mul_nonneg (show 0 ≤ 1/2-3*u/4 by linarith) hx]
    have h₁ := mul_nonneg (show 0 ≤ 7-3*u by linarith) (sq_nonneg x)
    have h₂ := mul_nonneg hu hh
    apply le_trans (env_mono ha' hu' h)
    unfold x at h₁ h₂
    unfold env
    linarith
  apply le_trans (env_mono ha' hu' hb)
  have h₁ : 3-2*a-u ≤ 2 := by linarith
  have h₂ : 3+2*a-2*a*u ≤ 4 := by linarith [mul_nonneg ha hu]
  have hh := mul_le_mul h₂ h₁ (by linarith) (by norm_num)
  unfold env
  linarith

