module

public import PeakReview.Proofs.PrevWidths

/-! Bounds refined by the previous loss in coordinate widths. -/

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

theorem phi_mono (h : a ≤ b) : phi a ≤ phi b := by
  have hh := max_le_max_left 0 (sub_le_sub h (le_refl 1))
  unfold phi
  linarith only [h,pow_le_pow_left₀ (le_max_left _ _) hh 2]

theorem phi_linear (h : a ≤ 1) : phi a = 1+a := by
  rw [phi,max_eq_left (by linarith : a-1 ≤ 0)]
  ring

theorem Data.aux (h : Data p) (he : 1/2 ≤ p.e) :
    p.s ≤ phi (p.D*decay p.f p.e) :=
  h.prefix.aux (Nat.le_succ p.t) p.i he

theorem Data.aux_pre (h : Data p) (he : 1/2 ≤ e₀ p) :
    p.m ≤ p.D*phi (p.D*decay (f₀ p) (e₀ p)) := by
  rw [Trial.m,abs_mul,abs_of_pos h.pos]
  exact mul_le_mul_of_nonneg_left (h.prefix.aux (show p.t-1 ≤ p.t+1 by omega) p.i he) h.pos.le

theorem Data.d0 (h : Data p) (he : 0 < p.e) :
    0 ≤ decay (f₀ p) (e₀ p) ∧ decay (f₀ p) (e₀ p) ≤ decay p.f p.e :=
  ⟨decay_nonneg h.past1.1 h.past1.2.1 (he.trans_le h.past.2.1),decay_mono h.past.1 h.past.2.1 he⟩

theorem Data.hm' (h : Data p) (he : 0 < p.e) (he' : e₀ p ≤ 2*p.e) :
    p.s ≤ 1+(decay p.f p.e-decay (f₀ p) (e₀ p))*p.m := by
  have h₀ : p.s ≤ 1+(f₀ p*p.m+e₀ p*p.nMag-2*max (p.f*p.m) (p.e*p.nMag)) := by
    rw [←add_sub_assoc]
    exact h.prev
  apply h₀.trans
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (decay_loss (f := f₀ p) h.f01.2 h.past1.2.1 he h.past.2.1) (m0 p))
  rcases le_total (p.f*p.m) (p.e*p.nMag) with ht|ht
  · rw [max_eq_right ht]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr ht)]
  rw [max_eq_left ht]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht (he.trans_le h.past.2.1).le]

theorem Data.hm (h : Data p) (he : 1/2 ≤ p.e) :
    p.s ≤ 1+(decay p.f p.e-decay (f₀ p) (e₀ p))*p.m :=
  h.hm' (by linarith) (by linarith [h.past1.2.1])

theorem Data.tight (h : Data p) (he : 1/2 ≤ p.e) (ht : p.D ≤ D)
    (hh : decay p.f p.e ≤ r) :
    p.s ≤ phi (D*r) ∧ p.m ≤ D*phi (D*r) := by
  obtain ⟨hl,hu⟩ := h.d0 (by linarith : 0 < p.e)
  have hd := h.pos.le.trans ht
  exact ⟨(h.aux he).trans (phi_mono (mul_le_mul ht hh (hl.trans hu) hd)),
    (h.aux_pre (he.trans h.past.2.1)).trans (mul_le_mul ht
      (phi_mono (mul_le_mul ht (hu.trans hh) hl hd))
      (phi_pos (mul_nonneg h.pos.le hl)).le hd)⟩

theorem Data.motion (h : Data p) (he : 1/2 ≤ p.e) (hs : 1 < p.s) :
    0 < decay p.f p.e ∧ 0 < p.m ∧ (p.s-1)/decay p.f p.e ≤ p.m := by
  have hh := h.hm he
  obtain ⟨hl,hu⟩ := h.d0 (by linarith : 0 < p.e)
  have hp : 0 < (decay p.f p.e-decay (f₀ p) (e₀ p))*p.m := by linarith
  have hd : 0 < decay p.f p.e := by linarith [pos_of_mul_pos_left hp (m0 p)]
  exact ⟨hd,pos_of_mul_pos_right hp (sub_nonneg.mpr hu),
    (div_le_iff₀ hd).mpr (by linarith only [hh,mul_nonneg hl (m0 p)])⟩

