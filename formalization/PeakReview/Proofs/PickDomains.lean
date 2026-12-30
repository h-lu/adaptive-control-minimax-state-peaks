module

public import PeakReview.Proofs.PickLoss

/-! Both immediate-switch tests imply the precise extra constraints of their corresponding section domains. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

theorem two_caps (h : b.valid) :
    (chart b).x+|(chart b).y| ≤ 2*(chart b).total-2*(chart b).height := by
  rw [←sum_V h,Gain.sum_abs b.V b.i,mul_add]
  linarith only [central_total h,totals h (other b.i)]

theorem sum_high (h : b.valid) (ht : 2+2*b.D < oneNorm b.V) :
    2*(chart b).p+2*b.D*(chart b).p < (chart b).x+|(chart b).y| := by
  rw [←sum_V h];linarith only [mul_lt_mul_of_pos_left ht (pos h)]

theorem immediate_sum (h : b.valid) (hz : ‖b.Z‖ ≤ b.D) (ht : 2+2*b.D < oneNorm b.V) :
    Zone.domain (key b .large) (chart b).data := by
  have hd : 0 < b.D := by linarith [h.1.1]
  have hp := pos h
  have hn := (firstLoss b h).1
  have hc := sum_high h ht
  have hu := two_caps h
  rw [Chart.total] at hu
  have hdp : 1 ≤ b.D*(chart b).p := by
    rw [mul_comm];exact (mul_Z h).ge.trans (mul_le_mul_of_nonneg_left hz hp.le)
  have ht' : 2+2*(chart b).p ≤ (chart b).x+|(chart b).y| := by linarith only [hdp,hc]
  rw [Zone.domain,show (key b .large).family = .large from rfl,key,Chart.h_eq (bounds h).u₀]
  refine ⟨?_,one_div_le_one_div_of_le hn hz,by change (chart b).height ≤ (chart b).k
                                               linarith only [hu,ht'],?_,ht',?_⟩
  · change (1/‖b.Z‖)/2 ≤ 1/b.D
    field_simp
    linarith [(lower_sum h.1 ht).2]
  · change 2*(chart b).p ≤ 1+(chart b).k-(chart b).height
    linarith only [hu,hc,mul_le_mul_of_nonneg_right h.1.1 hp.le]
  change 2*(chart b).p ≤ 1/b.D*((chart b).x+|(chart b).y|-2*(chart b).p)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hd]
  linarith only [hc]

theorem immediate_cap (h : b.valid) (hz : 2 < ‖b.Z‖) (hb : balance b.Z < 1)
    (ht : ‖b.V‖ ≤ oneNorm b.Z-1) : Zone.domain (key b .capped) (chart b).data := by
  have hp := pos h
  have hh := Gain.mag_other b.Z
  have hm (i : Fin 2) : (chart b).p*|b.V i| ≤ (chart b).total-2*(chart b).p := by
    have hv := mul_le_mul_of_nonneg_left ((abs_coord b.V i).trans ht) hp.le
    rw [mul_sub,mul_one,sum_Z h] at hv
    rw [Chart.total];linarith only [hv]
  refine ⟨one_div_le_one_div_of_le (by norm_num) hz.le,?_,max_le (hm (main b)) ?_⟩
  · have he : ‖b.Z‖ ≤ |b.Z (side b)|+1 := by unfold side main;linarith
    have hu := mul_le_mul_of_nonneg_left he hp.le
    rw [mul_Z h,mul_add,mul_one] at hu
    exact hu
  change |(chart b).y| ≤ (chart b).total-2*(chart b).p
  rw [abs_y h];exact hm _

