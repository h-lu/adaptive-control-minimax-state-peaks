module

public import PeakReview.Proofs.BalancedSection

/-! Scalar lower bounds for the common square in the balanced case. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

def offset (b c t : ℝ) := 1+c-(1+b)*t
def denom (b c t : ℝ) := max 1 |offset b c t|
def weight (b c t : ℝ) := 1 + max |t| |offset b c t|
def estimate (b c t : ℝ) := max (1-t) (max (1-b/(1+c)*t) (t-c/(1+b)))
def enough (b c t X H : ℝ) := 4*H*denom b c t ≤ weight b c t * estimate b c t * X

structure Slopes (b c B : ℝ) : Prop where
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  bB : b ≤ B
  cB : c ≤ B
  B1 : B ≤ 1
  bc : 2*b ≤ 1+c

theorem weight_offset (b c t : ℝ) : 1+offset b c t ≤ weight b c t :=
  add_le_add_right ((le_abs_self _).trans (le_max_right _ _)) _
theorem weight_t (b c t : ℝ) : 1+t ≤ weight b c t :=
  add_le_add_right ((le_abs_self _).trans (le_max_left _ _)) _
theorem est_gap (b c t : ℝ) : 1-t ≤ estimate b c t := le_max_left _ _
theorem est_j (b c t : ℝ) : 1-b/(1+c)*t ≤ estimate b c t :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem est_i (b c t : ℝ) : t-c/(1+b) ≤ estimate b c t :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem enough_shift (h : Slopes b c B) (hx : (2+B)*H ≤ X) (hh : 0 < H)
    (hn : 1 ≤ offset b c t) {L : ℝ} (hl : L ≤ estimate b c t) (hp : 0 ≤ L)
    (he : 4*offset b c t ≤ (1+offset b c t)*L*(2+B)) : enough b c t X H := by
  have hr : 0 ≤ offset b c t := zero_le_one.trans hn
  have hb := h.b0.trans h.bB
  have hh' := mul_pos (show 0 < 2+B by positivity) hh
  unfold enough denom
  rw [abs_of_nonneg hr,max_eq_right hn,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right he hh.le).trans
  rw [mul_assoc _ (2+B)]
  exact mul_le_mul (mul_le_mul (weight_offset ..) hl hp (by linarith [weight_offset b c t]))
    hx hh'.le (by exact mul_nonneg (by linarith [weight_offset b c t]) (hp.trans hl))

theorem negative (h : Slopes b c B) (hx : (2+B)*H ≤ X) (hh : 0 < H)
    (ht : t ≤ 0) : enough b c t X H := by
  have hb := h.b0.trans h.bB
  have hn : 1 ≤ offset b c t := by unfold offset;nlinarith [h.b0,h.c0]
  refine enough_shift h hx hh hn (est_gap ..) (by linarith) ?_
  have hu : offset b c t ≤ (1+B)*(1-t) := by unfold offset;nlinarith [h.bB,h.cB]
  have hp : 0 < 1+B := by positivity
  apply le_of_mul_le_mul_right _ hp
  have h₁ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2+B)
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ 1-t by linarith)
    (show 0 ≤ offset b c t*(2+B)*(1+B) by have := zero_le_one.trans hn;positivity)
  linarith [mul_nonneg (zero_le_one.trans hn) (sq_nonneg B)]

theorem offset_estimate (h : Slopes b c B) (ht : 0 ≤ t) (hr : 1 ≤ offset b c t) :
    (1+B+B*offset b c t)/(1+B)^2 ≤ 1-b/(1+c)*t := by
  have hb := h.b0
  have hc := h.c0
  have hB := hb.trans h.bB
  have hp : 0 < 1+c := by positivity
  have hu : offset b c t ≤ 1+c := by unfold offset;nlinarith
  have h₁ : (1+B+B*offset b c t)/(1+B)^2 ≤ (1+c+B*offset b c t)/((1+B)*(1+c)) := by
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hB (show 0 ≤ offset b c t by linarith))
      (sub_nonneg.mpr h.cB)]
  apply h₁.trans
  have h₂ : (1+c+B*offset b c t)/((1+B)*(1+c)) ≤
      (1+c+b*offset b c t)/((1+b)*(1+c)) := by
    field_simp
    linarith [mul_nonneg (sub_nonneg.mpr h.bB) (sub_nonneg.mpr hu)]
  apply h₂.trans_eq
  unfold offset
  field_simp
  ring


theorem high_offset (h : Slopes b c B) (hx : (2+B)*H ≤ X) (hh : 0 < H)
    (ht : 0 ≤ t) (hr : 1 ≤ offset b c t) : enough b c t X H := by
  let r := offset b c t
  have hB := h.b0.trans h.bB
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hd : 0 ≤ r-1 := sub_nonneg.mpr hr
  have hd' : r-1 ≤ B := by unfold r offset;nlinarith [h.cB,h.b0]
  apply enough_shift h hx hh hr ((offset_estimate h ht hr).trans (est_j b c t))
    (by change 0 ≤ (1+B+B*r)/(1+B)^2;positivity)
  change 4*r ≤ (1+r)*((1+B+B*r)/(1+B)^2)*(2+B)
  field_simp
  have hpos : 0 ≤ B^2*(r-1)^2 + 2*B*(r-1)^2 + B*(r-1) := by positivity
  linarith

theorem denom_one (h : Slopes b c B) (ht : t ≤ 1) (hr : offset b c t ≤ 1) :
    denom b c t = 1 := by
  apply max_eq_left
  rw [abs_le]
  exact ⟨by unfold offset;nlinarith [h.b0,h.bB,h.B1,h.c0],hr⟩

theorem small_slope (h : Slopes b c B) (hx : 0 < X) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : offset b c t ≤ 1) (hb : b ≤ 1/3) (hg : 2*H ≤ (1-t)*X) :
    enough b c t X H := by
  have hf : b/(1+c) ≤ b := div_le_self h.b0 (le_add_of_nonneg_right h.c0)
  have hw : 2-(1+b)*t ≤ weight b c t := by
    apply le_trans _ (weight_offset ..)
    unfold offset;linarith [h.c0]
  have he : 1-b*t ≤ estimate b c t := by
    apply le_trans _ (est_j ..)
    nlinarith
  have h₁ : 0 ≤ 1-b*t := by nlinarith [h.b0]
  have h₂ : 0 ≤ 2-(1+b)*t := by nlinarith [h.b0]
  have h₃ : 2*(1-t) ≤ (2-(1+b)*t)*(1-b*t) := by
    nlinarith [mul_nonneg h.b0 (sq_nonneg t),sq_nonneg (b*t)]
  rw [enough,denom_one h ht' hr,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (h₃.trans (mul_le_mul hw he h₁ (h₂.trans hw))) hx.le)
  linarith

