module

public import PeakReview.Proofs.StartBudget

/-! The small-radius weighted test at all later observations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

namespace Start

variable {U V : ℝ} {B C : Rows 2}

theorem Budget.large (h : Budget D H)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (he : 1/2 ≤ e) (he' : e ≤ 1)
    (hs : s ≤ 1+D*H*decay f e) :
    f+e*P D-D*f*e*(2+2*D)+D*f*(f+e)*s ≤ 2+2*D := by
  have hd := h.pos
  have hp : 0 < e := by linarith
  have hH : 0 < H := by linarith [h.base]
  have h₁ : (f+e)*(D*H) ≤ 1 := by
    linarith [h.product,mul_le_mul_of_nonneg_right (show f+e ≤ 2 by linarith) (mul_pos hd hH).le]
  have h₂ : (f+e)*(D*H) ≤ (1+D)*e := by
    linarith [mul_le_mul_of_nonneg_right (show f+e ≤ 3*e by linarith) (mul_pos hd hH).le,
      mul_le_mul_of_nonneg_right h.rate hp.le]
  have heq : decay f e = (1-f)+(1-e)/e := by
    rw [decay,sub_div,div_self hp.ne'];ring
  rw [heq] at hs
  have hr : (f+e)*(s-1) ≤ (1-f)+(1+2*D)*(1-e) := by
    have ha := mul_le_mul_of_nonneg_left hs (show 0 ≤ f+e by linarith)
    have hb := mul_le_mul_of_nonneg_right h₂ (div_nonneg (sub_nonneg.mpr he') hp.le)
    rw [mul_assoc (1+D),mul_div_cancel₀ _ hp.ne'] at hb
    linarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hf'),
      mul_nonneg hd.le (sub_nonneg.mpr he')]
  have h₃ : 0 ≤ 1-2*D^2 := by nlinarith [h.low]
  unfold P
  linarith [mul_nonneg h₃ (show 0 ≤ 1-f+(1-e) by linarith),
    mul_nonneg (show 0 ≤ 2*D*(1+2*D) by positivity)
      (mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr he')),
    mul_le_mul_of_nonneg_left hr (mul_nonneg hd.le hf)]

theorem Budget.small (h : Budget D H) (ha : 0 ≤ a) (ha' : a ≤ f) (hf : f ≤ 1)
    (he : 0 ≤ e) (he' : e < 1/2) (hs : s ≤ P D) (hv : V ≤ P D) :
    a+a*D*(f-a)*s+e*V ≤ 2+2*D := by
  have hd := h.pos
  have hp := P_pos hd.le
  have h₁ : a*(f-a) ≤ 1/4 := by nlinarith [sq_nonneg (a-1/2)]
  have h₂ : a*(f-a)*s ≤ P D/4 := by
    linarith [mul_le_mul_of_nonneg_left hs (mul_nonneg ha (sub_nonneg.mpr ha')),
      mul_le_mul_of_nonneg_right h₁ hp.le]
  have h₃ : e*V ≤ P D/2 := by
    linarith [mul_le_mul_of_nonneg_left hv he,mul_le_mul_of_nonneg_right he'.le hp.le]
  nlinarith [h.peak,h.low,mul_le_mul_of_nonneg_left h₂ hd.le,
    mul_le_mul_of_nonneg_left h.peak hd.le]

theorem Budget.next (h : Budget D H)
    (ha : 0 ≤ a) (ha' : a ≤ f) (hf : f ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ e) (he : e ≤ 1)
    (hs : s ≤ P D) (hz : f*s+e*t ≤ 2+2*D)
    (hx : 1/2 ≤ e → s ≤ 1+D*H*decay f e)
    (hu : U ≤ 1+D*(f*s+e*t)-2*D*max (a*s) (b*t))
    (hv : V ≤ P D) (hv' : V ≤ 1+D*(s+t)) (hv₀ : 0 ≤ V) : a*U+b*V ≤ 2+2*D := by
  have hd := h.pos
  have hp := P_pos hd.le
  have he₀ := hb.trans hb'
  have hf₀ := ha.trans ha'
  have h₁ := mul_le_mul_of_nonneg_left hu ha
  have hm := mul_le_mul_of_nonneg_left (le_max_right (a*s) (b*t))
    (show 0 ≤ 2*D*a by positivity)
  rcases le_or_gt V (2*D*a*t) with hV|hV
  · have h₂ : a*U+b*V ≤ a*P D := by
      unfold P
      linarith [mul_le_mul_of_nonneg_left hV hb,
        mul_le_mul_of_nonneg_left hz (mul_nonneg hd.le ha)]
    exact h₂.trans ((mul_le_of_le_one_left hp.le (ha'.trans hf)).trans h.peak)
  have htrans : a*U+b*V ≤ a*(1+D*(f*s+e*t)-2*D*max (a*s) (e*t))+e*V := by
    rcases max_choice (a*s) (e*t) with h'|h' <;> rw [h']
    · linarith [mul_le_mul_of_nonneg_right hb' hv₀,mul_le_mul_of_nonneg_left (le_max_left (a*s) (b*t)) (show 0 ≤ 2*D*a by positivity)]
    linarith [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hV.le)]
  apply htrans.trans
  rcases lt_or_ge e (1/2) with he'|he'
  · apply le_trans _ (h.small ha ha' hf he₀ he' hs hv)
    linarith [mul_le_mul_of_nonneg_left (le_max_left (a*s) (e*t)) (mul_nonneg ha hd.le),
      mul_le_mul_of_nonneg_left (le_max_right (a*s) (e*t)) (mul_nonneg ha hd.le)]
  have hz' : a*(1+D*(f*s+e*t)-2*D*max (a*s) (e*t))+e*V ≤
      a*(1+D*f*s-D*e*t)+e*V := by
    linarith [mul_le_mul_of_nonneg_left (le_max_right (a*s) (e*t)) (mul_nonneg ha hd.le)]
  apply hz'.trans
  rcases le_total (1+D*f*s-D*e*t) 0 with hc|hc
  · linarith [h.peak,mul_nonpos_of_nonneg_of_nonpos ha hc,mul_le_mul_of_nonneg_left hv he₀,
      mul_le_of_le_one_left hp.le he]
  apply le_trans _ (h.large hf₀ hf he' he (hx he'))
  have hv'' := mul_le_mul_of_nonneg_left hv' (mul_nonneg he₀ hf₀)
  have hv₁ := mul_le_mul_of_nonneg_left hv (mul_nonneg he₀ (sub_nonneg.mpr hf))
  unfold P at hv₁ ⊢
  linarith [mul_le_mul_of_nonneg_right ha' hc]

