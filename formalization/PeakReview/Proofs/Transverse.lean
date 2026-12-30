module

public import PeakReview.Proofs.Phi
public import PeakReview.Proofs.Deviation

/-! The auxiliary estimate with a small transverse radius, including the crossing step. -/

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

theorem cross_half (hD : 0 < D) (ht : D ≤ 4/3)
    (ha : 0 ≤ a) (ha' : a ≤ f) (hf : f ≤ 1)
    (hb : b < 1/2) (he : 1/2 ≤ e) (he' : e ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ phi (D*decay f e)) (hr : 0 ≤ r) (hr' : r ≤ P D) :
    1+D*(f*s+e*r)-2*D*max (a*s) (b*r) ≤ phi (D*(2-a))+D*P D*(1-2*b) := by
  have hm : max (a*s) (1/2*r) ≤ max (a*s) (b*r)+(1/2-b)*r := by
    have hp := mul_nonneg (sub_nonneg.mpr hb.le) hr
    exact max_le (by linarith [le_max_left (a*s) (b*r)])
      (by linarith [le_max_right (a*s) (b*r)])
  have h := balance_loss (f := f) (ha'.trans hf) he' le_rfl he hs r
  have h₁ := phi_step hD ht ha ha' hf le_rfl he he' hs'
  rw [show decay a (1/2) = 2-a by norm_num [decay]] at h h₁
  linarith [mul_le_mul_of_nonneg_left h hD.le,mul_le_mul_of_nonneg_left hm hD.le,
    mul_le_mul_of_nonneg_left (show (1-2*b)*r ≤ (1-2*b)*P D from
      mul_le_mul_of_nonneg_left hr' (by linarith)) hD.le]

theorem below_half (hD : 0 < D) (ht : D ≤ 4/3)
    (ha : 1/2 ≤ a) (ha' : a ≤ f) (hf : f ≤ 1) (hb : b ≤ e) (he : e < 1/2)
    (hs : s ≤ phi (D*(2-f))+D*P D*(1-2*e)) (hr : r ≤ P D) :
    1+D*(f*s+e*r)-2*D*max (a*s) (b*r) ≤ phi (D*(2-a))+D*P D*(1-2*b) := by
  have h₀ : 0 ≤ D*(f-a) := mul_nonneg hD.le (sub_nonneg.mpr ha')
  have h₁ : D*(f-a) ≤ 1 := by nlinarith
  have h₂ := phi_step (s := phi (D*decay f (1/2))) hD ht (show 0 ≤ a by linarith) ha' hf
    le_rfl le_rfl (by norm_num) le_rfl
  rw [show decay a (1/2) = 2-a by norm_num [decay],
    show decay f (1/2) = 2-f by norm_num [decay]] at h₂
  have hm := mul_le_mul_of_nonneg_left
    (show a*s+b*r ≤ 2*max (a*s) (b*r) by
      linarith [le_max_left (a*s) (b*r),le_max_right (a*s) (b*r)]) hD.le
  have hp := mul_nonneg (mul_pos hD (P_pos hD.le)).le (show 0 ≤ 1-2*e by linarith)
  linarith [mul_le_mul_of_nonneg_left hs h₀,mul_le_of_le_one_left hp h₁,
    mul_le_mul_of_nonneg_left hr (mul_nonneg hD.le (sub_nonneg.mpr hb)),
    mul_nonneg (mul_pos hD (P_pos hD.le)).le (sub_nonneg.mpr hb)]

theorem Prefix.aux' (h : Prefix T k) (hl : l ≤ k+1) (i)
    (he : T.radAt l i (other i) < 1/2) (hf : 1/2 ≤ T.radAt l i i) :
    |T.x l i| ≤ phi (T.D*(2-T.radAt l i i))+T.D*P T.D*(1-2*T.radAt l i (other i)) := by
  induction l with
  | zero =>
    rw [h.zero,Pi.zero_apply,abs_zero]
    exact add_nonneg (phi_pos (mul_nonneg h.pos.le (by linarith [(h.width hl i i).2]))).le
      (mul_nonneg (mul_pos h.pos (P_pos h.pos.le)).le (by linarith))
  | succ l ih =>
    have hb := h.band (Nat.le_of_succ_le_succ hl)
    have hlo : l ≤ k+1 := by omega
    have hv := (abs_coord (T.x l) (other i)).trans (h.norm hlo)
    have he' : T.radAt (l+1) i (other i) ≤ T.radAt l i (other i) := hb.anti _ _
    have hf' : T.radAt (l+1) i i ≤ T.radAt l i i := hb.anti _ _
    apply (hb.clip i).trans
    rcases le_or_gt (1/2) (T.radAt l i (other i)) with hh|hh
    · exact cross_half h.pos h.maxD (h.width hl i i).1 hf' (h.width hlo _ _).2 he hh
        (h.width hlo _ _).2 (abs_nonneg _) (h.aux hlo i hh) (abs_nonneg _) hv
    exact below_half h.pos h.maxD hf hf' (h.width hlo _ _).2 he' hh (ih hlo hh (hf.trans hf')) hv

