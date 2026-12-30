module

public import PeakReview.Proofs.AffineEnds

/-! Original projection expansion and the endpoint caps in the two ranges. -/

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

def rate (d : Pair) := d.τ/(d.b-d.a)
def actual (d : Pair) : Score := ⟨rate d*d.Bx,d.P₀*d.m-d.Q₀*d.f,d.b*|d.P₀|,d.b*d.Q₀⟩
def cut (d : Pair) (short : Bool) :=
  if short then 2*d.a-d.b else d.A*(1+d.b)-1
def base (d : Pair) (short : Bool) := if short then 2*(d.b-d.a) else 0
def middle (d : Pair) (short : Bool) :=
  if short then min d.b (2*(d.b-d.a)) else d.b

theorem coef (H : d.Concern l) : 0 ≤ (actual d).coef :=
  mul_nonneg (div_nonneg H.excess.le (sub_nonneg.mpr H.hot.lt.le)) H.positive.2.2.le

theorem strict (H : d.Concern l) : 2 < (actual d).atR d.r ((d.b-d.a)*d.Z) := by
  have hh := H.positive.2.1
  have hv : 2 < d.g-d.c*d.s := by linarith
  rw [d.expand_g H.hot.bp.ne'] at hv
  have hw : d.b*d.P₀*d.w ≤ d.b*|d.P₀| *(1-|d.r|) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg H.b]
    exact mul_le_mul_of_nonneg_left H.w (mul_nonneg H.b (abs_nonneg _))
  have hy := mul_le_mul_of_nonneg_left (abs_le.mp H.y).1 (mul_nonneg H.b H.hot.Qlo)
  have he : rate d*d.Bx*((d.b-d.a)*d.Z) = d.τ*d.Bx*d.Z := by
    rw [show rate d*d.Bx*((d.b-d.a)*d.Z) = rate d*(d.b-d.a)*d.Bx*d.Z by ring,
      rate,div_mul_cancel₀ _ (sub_pos.mpr H.hot.lt).ne']
  simp only [Score.atR,actual,he]
  linarith

theorem long_cap (H : d.Concern l) (hm : 2 < d.M) (ha : 0 < d.A) :
    (d.b-d.a)*d.Z ≤ (1-d.A)/d.A+(1-d.A)/d.A*d.r := by
  have hb : d.b*d.T ≤ 1 := (le_max_right _ _).trans (H.long hm)
  have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr H.hot.Ahi.le)
  apply le_of_mul_le_mul_right _ ha
  rw [add_mul,mul_right_comm _ d.r,div_mul_cancel₀ _ ha.ne',rT]
  linarith [congrArg (fun x => x*d.Z) H.hot.Ab]

theorem checked_cases (H : d.Concern l) {short : Bool} (hm : short = true ↔ d.M ≤ 2)
    (h₁ : (actual d).atR (-1) (base d short) ≤ 2)
    (h₂ : (actual d).atR 0 (middle d short) ≤ 2)
    (h₃ : (actual d).atR d.a (d.b-d.a) ≤ 2)
    (h₄ : (actual d).atR (cut d short) (d.b-cut d short) ≤ 2) : False := by
  apply (strict H).not_ge
  rcases le_or_gt (cut d short) d.r with hr|hr
  · refine Score.right (coef H) hr H.r_le H.weighted h₄ h₃ ?_
    intro hz
    cases short
    · exact h₂
    simp only [cut,ite_true] at hz
    rwa [middle,ite_eq_left rfl,min_eq_left (by linarith)] at h₂
  cases short
  · have hm' : 2 < d.M := lt_of_not_ge fun hh => Bool.false_ne_true (hm.mpr hh)
    have ha : 0 < d.A := H.hot.Alo.lt_of_ne (by
      intro he;rw [cut,ite_eq_right (by decide),←he,zero_mul,zero_sub] at hr
      exact hr.not_ge H.rneg)
    refine Score.left (coef H) H.rneg hr.le ((1-d.A)/d.A) ((1-d.A)/d.A)
      (long_cap H hm' ha) (by rw [sub_self];exact h₁) h₄ ?_ ?_
    · simp only [cut,Bool.false_eq_true,ite_false];field_simp;ring
    intro hz
    apply le_trans _ h₂
    apply Score.mono (coef H)
    simp only [cut,Bool.false_eq_true,ite_false] at hz
    change (1-d.A)/d.A ≤ d.b
    rw [div_le_iff₀ ha];linarith
  have hh := H.zmax.trans (hm.mp rfl)
  refine Score.left (coef H) H.rneg hr.le (2*(d.b-d.a)) 0 ?_
    (by rw [sub_zero];exact h₁) h₄ ?_ ?_
  · rw [zero_mul,add_zero,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr H.hot.lt.le)
  · simp [cut];ring
  intro hz
  simp only [cut,ite_true] at hz
  rwa [middle,ite_eq_left rfl,min_eq_right (by linarith)] at h₂

