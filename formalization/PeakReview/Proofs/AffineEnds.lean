module

public import PeakReview.Proofs.NoNegative

/-! A piecewise affine projection maximum occurs at one of four explicit points. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plus

open Scalar Scalar.Pair

variable {d : Pair} {l a b r w y z : ℝ} {k : PlusKey}

structure Score where
  coef : ℝ
  slope : ℝ
  noise : ℝ
  offset : ℝ

def Score.atR (s : Score) (r w : ℝ) :=
  s.coef*w+s.slope*r+s.noise*(1-|r|)+s.offset

variable {s : Score}

theorem Score.mono (h : 0 ≤ s.coef) (r : ℝ) : Monotone (s.atR r) := by
  intro a b hab;unfold atR;linarith [mul_le_mul_of_nonneg_left hab h]

theorem Score.ends (s : Score) {x y r : ℝ} (h₁ : x ≤ r) (h₂ : r ≤ y)
    (h : y ≤ 0 ∨ 0 ≤ x) (A B : ℝ)
    (hx : s.atR x (A+B*x) ≤ 2) (hy : s.atR y (A+B*y) ≤ 2) :
    s.atR r (A+B*r) ≤ 2 := by
  rcases h₁.eq_or_lt with rfl|h₁
  · exact hx
  have hh : (y-x)*s.atR r (A+B*r) =
      (y-r)*s.atR x (A+B*x)+(r-x)*s.atR y (A+B*y) := by
    unfold atR
    rcases h with h|h
    · rw [abs_of_nonpos (h₂.trans h),abs_of_nonpos (h₁.le.trans (h₂.trans h)),abs_of_nonpos h]
      ring
    rw [abs_of_nonneg (h.trans h₁.le),abs_of_nonneg h,abs_of_nonneg (h.trans (h₁.le.trans h₂))]
    ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h₁.trans_le h₂))
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h₂),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h₁.le)]

theorem Score.segment (s : Score) {x y r : ℝ} (h₁ : x ≤ r) (h₂ : r ≤ y)
    (A B : ℝ) (hx : s.atR x (A+B*x) ≤ 2) (hy : s.atR y (A+B*y) ≤ 2)
    (h₀ : x ≤ 0 → 0 ≤ y → s.atR 0 A ≤ 2) : s.atR r (A+B*r) ≤ 2 := by
  rcases le_total y 0 with h|h
  · exact s.ends h₁ h₂ (.inl h) _ _ hx hy
  rcases le_total 0 x with h'|h'
  · exact s.ends h₁ h₂ (.inr h') _ _ hx hy
  have hh := h₀ h' h
  rcases le_total r 0 with hr|hr
  · exact s.ends h₁ hr (.inl le_rfl) _ _ hx (by simpa)
  exact s.ends hr h₂ (.inr le_rfl) _ _ (by simpa) hy

theorem Score.right (hs : 0 ≤ s.coef) (hr : z ≤ r) (ha : r ≤ a) (hw : w ≤ b-r)
    (hz : s.atR z (b-z) ≤ 2) (hh : s.atR a (b-a) ≤ 2)
    (h₀ : z ≤ 0 → s.atR 0 b ≤ 2) : s.atR r w ≤ 2 := by
  apply (Score.mono hs r hw).trans
  rw [show b-r = b+(-1)*r by ring]
  refine s.segment hr ha _ _ ?_ ?_ (fun h _ => h₀ h)
  · rwa [show b+(-1)*z = b-z by ring]
  rwa [show b+(-1)*a = b-a by ring]

theorem Score.left (hs : 0 ≤ s.coef) (hr : -1 ≤ r) (hz : r ≤ z) (A B : ℝ)
    (hw : w ≤ A+B*r) (h₁ : s.atR (-1) (A-B) ≤ 2) (h₂ : s.atR z (b-z) ≤ 2)
    (he : A+B*z = b-z) (h₀ : 0 ≤ z → s.atR 0 A ≤ 2) : s.atR r w ≤ 2 := by
  apply (Score.mono hs r hw).trans
  exact s.segment hr hz _ _ (by rw [show A+B*(-1)=A-B by ring];exact h₁)
    (by rwa [he]) (fun _ h => h₀ h)

