module

public import PeakReview.Proofs.SaturatePositive

/-! The negative-projection endpoint estimate by a square and a single affine interpolation. -/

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

theorem Good.one_side (H : d.Good) (hw : d.w ≤ 0) (hf : 0 ≤ d.f) :
    d.L ≤ |d.r| *(|d.h|+d.E)+d.b*(1-|d.r|)+d.b*|d.h|+d.a*d.E := by
  have hdet : |d.h*d.f-d.m*d.e| ≤ |d.h|+d.E := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) H.f)
      ((mul_le_of_le_one_right (abs_nonneg _) H.e).trans H.m)
  have h₁ : (d.h*d.f-d.m*d.e)*d.r ≤ |d.r| *(|d.h|+d.E) := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
  have h₂ : -(d.b*d.e*d.w) ≤ d.b*(1-|d.r|) := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg H.b]
    exact mul_le_mul (mul_le_of_le_one_right H.b H.e) H.w (abs_nonneg _) H.b
  have h₃ : (d.b*d.h-d.a*d.m)*d.y ≤ d.b*|d.h|+d.a*d.E := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) H.y).trans
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg H.b,abs_of_nonneg H.a]
    exact add_le_add_right (mul_le_mul_of_nonneg_left H.m H.a) _
  unfold L
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg H.a hf) hw]

theorem Good.sat_bound (H : d.Good) (hz : 1 ≤ d.Z) (ht : |d.t| ≤ d.Z)
    (hx : d.X ≤ -d.Z) (hs : 0 < d.sat) :
    d.w ≤ 0 ∧ 0 ≤ d.f ∧ -d.b ≤ d.h ∧ d.h ≤ d.E-|d.r| := by
  have h₁ := (neg_le_abs (d.m*d.t)).trans
    ((abs_mul ..).le.trans (mul_le_mul H.m ht (abs_nonneg _) H.E₀))
  unfold sat c at hs
  unfold X at hx;unfold E at h₁ ⊢
  have hl : -d.b < d.h := by linarith [(abs_le.mp H.f).2]
  have h₂ := le_mul_of_one_le_right (show 0 ≤ d.h+d.b by linarith) hz
  exact ⟨by linarith,by linarith [(abs_le.mp H.w₁).1],hl.le,by linarith [(abs_le.mp H.w).1]⟩

theorem Good.sat_negative (H : d.Good) (ha : d.a ≤ d.b) (hw : d.w ≤ 0)
    (hf : 0 ≤ d.f) (hl : -d.b ≤ d.h) (hu : d.h ≤ d.E-|d.r|) :
    d.L+d.sat/2 ≤ 2 := by
  have he := H.one_side hw hf
  have hs : d.sat ≤ d.h+d.b := by unfold sat c;linarith [(abs_le.mp H.f).2]
  have ha' := mul_le_mul_of_nonneg_right ha H.E₀
  rcases le_total 0 d.h with hh|hh
  · rw [abs_of_nonneg hh] at he
    have hv := mul_le_mul_of_nonneg_left hu (add_nonneg (abs_nonneg d.r) H.b)
    have hr := mul_le_of_le_one_left (abs_nonneg d.r) H.r₁
    unfold E at he ha' hv hu
    linarith [sq_nonneg (d.b+|d.r|-3/4),abs_nonneg d.r]
  let v := |d.h|
  have hv : v ≤ d.b := by unfold v;rw [abs_of_nonpos hh];linarith
  have hv' : v ≤ 1 := H.h₁
  have ha₀ := mul_le_of_le_one_left H.E₀ H.a₁
  have h₀ : 3*d.b/2+(d.b-1/2)*v+d.a*d.E ≤ 2 := by
    unfold E at ha₀ ⊢
    linarith [mul_le_of_le_one_left (show 0 ≤ v from abs_nonneg _) H.b₁,H.b₁]
  have h₁ : 1-d.b/2+(1/2+d.b)*v+d.a*d.E ≤ 2 := by
    unfold E at ha₀ ⊢
    linarith [mul_le_of_le_one_right H.b hv']
  have h₂ := mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr H.r₁)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg d.r)
  unfold v E at h₂ h₃
  unfold E at he
  linarith [abs_of_nonpos hh]

theorem Crosses.first_large (H : d.Crosses true) : d.b < d.a := by
  by_contra! hab
  obtain ⟨hx,hl⟩ := H.saturated hab
  have hh : d.Good := H.legal
  have hs : d.s < 0 := (H.signs.resolve_left (fun h => H.first_pos hab h.1)).1
  have he : d.excessAt true = d.sat := by rw [excessAt,hl,sat,sub_neg_eq_add];rfl
  obtain ⟨hw,hf,hl',hu⟩ := hh.sat_bound H.Z H.t hx.le (he ▸ H.hot)
  linarith [hh.sat_negative hab hw hf hl' hu,H.neg_gap hs]

