module

public import PeakReview.Proofs.HighLocal

/-!
Supplementary sufficient tests for the high case of the correction proof.
A line is a lower bound for the loss as a function of the *actual* second
component. It keeps this component correlated with the left term.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.CorrectionProof

open Plane.Coeff Plane.Coeff.High

variable {p : Trial} {B : Box} {M N A b d : ℚ}

def Line (p : Trial) (b d : ℚ) : Prop :=
  (d : ℝ) + b * (p.v - 1) ≤ slack p

def fitsLine (B : Box) (A b d : ℚ) : Bool :=
  let k := 1 - b
  let t := 3/4 + B.S + b - d
  decide (0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ t ∧
    k * B.g + B.E * t ≤ 7/2 ∧
    quadraticQ (B.g + k * B.S) B.S A + B.E * t ≤ 7/2)

/-- When the current coefficient is below the complementary slope,
use the affine bound. Otherwise the maximum reduces to a concave
quadratic on the entire interval of admissible coefficients. -/
theorem fitsLine_sound (h : Live B p) (hy : p.e * p.v ≤ 3/4 + p.f * p.s)
    (ha : p.a ≤ A) (hl : Line p b d) (hc : fitsLine B A b d = true) : p.htest := by
  unfold fitsLine at hc
  simp only [decide_eq_true_iff] at hc
  obtain ⟨_, hb, ht, hh, hq⟩ := hc
  have hk := real_le (sub_nonneg.mpr hb)
  have ht' := real_le ht
  have hh' := real_le hh
  have hq' := real_le hq
  push_cast at hk ht' hh' hq'
  have hr : p.e * (3/4 + p.r) ≤ (B.E:ℝ) * (3/4 + B.S + b - d) +
      (1 - b) * (p.e * p.v) := by
    unfold Line slack at hl
    have hr' : 3/4 + p.r ≤ 3/4 + B.S + b - d + (1 - b) * p.v := by
      linarith only [hl, h.s_bound]
    linarith only [mul_le_mul_of_nonneg_left hr' h.d.e01.1,
      mul_le_mul_of_nonneg_right h.erange.2 ht']
  change leftTerm p + p.e * (3/4 + p.r) ≤ 7/2
  rcases le_total p.a (1 - (b:ℝ)) with hu | hu
  · linarith only [hr, hh', h.d.left₁,
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h.g_bound hk]
  have hp : leftTerm p + (1 - b) * (p.e * p.v) ≤
      p.a * ((B.g:ℝ) + (1 - b) * B.S - B.S * p.a) := by
    have hu' := mul_le_mul_of_nonneg_left h.s_bound hk
    rcases le_total (p.a * p.s) (p.e * p.v) with hm | hm
    · have ho := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hm)
      have hx := mul_le_mul (sub_le_sub h.frange.2 (le_refl p.a))
        h.s_bound (s0 p) (sub_nonneg.mpr (h.d.af.trans h.frange.2))
      rw [Box.g]
      push_cast
      linarith only [h.d.left₁, ho, mul_le_mul_of_nonneg_left hx h.d.a0,
        mul_le_mul_of_nonneg_left hu' h.d.a0]
    linarith only [h.left_second, mul_le_mul_of_nonneg_left hm hk,
      mul_le_mul_of_nonneg_left hu' h.d.a0]
  have hs := Rat.cast_nonneg.mp ((s0 p).trans h.s_bound)
  have hg := Rat.cast_pos.mp h.g_pos
  have hq₀ := Boxes.quadratic_le (add_nonneg hg.le (mul_nonneg (sub_nonneg.mpr hb) hs))
    hs (Rat.cast_nonneg.mp (h.d.a0.trans ha)) h.d.a0 ha
  push_cast at hq₀
  linarith only [hp, hq₀, hq', hr]

def alpha (B : Box) (M : ℚ) := B.s / (2 * M)
def baseLoss (B : Box) (M N : ℚ) :=
  alpha B M * (B.s - 1 - 2 * (1 - B.e) * N)

theorem weakLine (h : Region B p M N) : Line p (B.rate M N) 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := h.rate_cap'
  simpa [Line] using h.d.weak_loss h₀ h₁ h₂

theorem jointLine (h : Region B p M N) : Line p (alpha B M) (baseLoss B M N) := by
  have hh := h.d.higher_loss h.hm h.hn h.srange.1 (le_refl p.v) h.erange.1 h.s0' h.mp
  unfold Line baseLoss alpha
  push_cast
  convert hh using 1
  ring

/-- Retain the common predecessor in the two previous-state inequalities. -/
def gap (B : Box) := 1 - 2 * B.f + B.f / B.e
def minimumM (B : Box) := (B.s - 1) / gap B

theorem lowerM (h : Live B p) (he : 1 ≤ 2 * B.e) (hs : 1 < B.s) (hg : 0 < gap B) :
    (0:ℝ) < minimumM B ∧ (minimumM B:ℝ) ≤ p.m := by
  have he' : 1 ≤ 2 * (B.e:ℝ) := by simpa using real_le he
  have hs' : 1 < (B.s:ℝ) := by simpa using real_lt hs
  have he₀ : 0 < (B.e:ℝ) := by linarith
  have h₁ : (B.s:ℝ) - 1 ≤ p.m + p.nMag - 2 * B.f * p.m := by
    linarith only [h.d.before.1, h.d.Lsum, h.srange.1,
      mul_le_mul_of_nonneg_right h.frange.1 (m0 p)]
  have h₂ : (B.s:ℝ) - 1 ≤ p.m + p.nMag - 2 * B.e * p.nMag := by
    linarith only [h.d.before.2.1, h.d.Lsum, h.srange.1,
      mul_le_mul_of_nonneg_right h.erange.1 (n0 p)]
  have hp : (0:ℝ) < gap B := Rat.cast_pos.mpr hg
  rw [minimumM, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  refine ⟨div_pos (sub_pos.mpr hs') hp, (div_le_iff₀ hp).mpr ?_⟩
  rw [gap]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr he'), h₂]

def cap (B : Box) := min B.F (B.Z / (B.s * minimumM B))
def offset (B : Box) (M N : ℚ) :=
  B.rate M N * (2 * B.f * minimumM B + B.s - 3) / 2

/-- The sign alternative uses the same strip and support inequalities
as the original subdivision. The new lower bound improves both sides. -/
theorem signs (h : Region B p M N) (he : 1 ≤ 2 * B.e) (hs : 1 < B.s)
    (hg : 0 < gap B) :
    Line p (-(B.rate M N) / 2) (offset B M N) ∨ p.a ≤ cap B := by
  have hs' : 1 < (B.s:ℝ) := by simpa using real_lt hs
  obtain ⟨hp, hm⟩ := lowerM h.toLive he hs hg
  obtain ⟨hr, hm', hn⟩ := h.rate_cap'
  have ha : (B.rate M N:ℝ) * (2*p.f*minimumM B + p.s - 2 - p.v) ≤ 2*slack p ∨
      p.a * p.s * minimumM B ≤ B.Z := by
    rcases (v0 p).eq_or_lt with hv | hv
    · left
      have ht := le_antisymm (h.trange.1.trans_eq hv.symm) h.t0
      have hz : (B.rate M N:ℝ) ≤ 0 := by
        rw [Box.rate]; push_cast; rw [ht, zero_div]; exact min_le_right _ _
      rw [le_antisymm hz hr]
      linarith only [h.d.slack0]
    exact h.d.direction (hs'.trans_le h.srange.1) hv hr hm' hn hp.le hm
      (h.tight he).1 (h.tight he).2
  rcases ha with ha | ha
  · left
    unfold Line offset
    push_cast
    have hl : 2 * (B.f:ℝ) * minimumM B + B.s - 2 - p.v ≤
        2 * p.f * minimumM B + p.s - 2 - p.v := by
      linarith only [mul_le_mul_of_nonneg_right h.frange.1 hp.le, h.srange.1]
    linarith only [ha, mul_le_mul_of_nonneg_left hl hr]
  right
  rw [cap, Rat.cast_min, Rat.cast_div, Rat.cast_mul]
  refine le_min (h.d.af.trans h.frange.2) ?_
  rw [le_div_iff₀ (mul_pos (zero_lt_one.trans hs') hp)]
  linarith only [ha, mul_le_mul_of_nonneg_right h.srange.1 (mul_nonneg h.d.a0 hp.le)]

end StatePeaks.Proof.CorrectionProof
