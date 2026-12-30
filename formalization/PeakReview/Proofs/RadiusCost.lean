module

public import PeakReview.Proofs.DecayStep

/-! Charging a large state or previous regressor to a decrease of the transverse radius. -/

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

def fresh (D q s : ℝ) := min q (max 0 (s-1)/D)
def earlier (D q m : ℝ) := min q (max 0 (m-D)/D^2)

theorem cost_le (hf : f ≤ 1) (he₀ : 0 ≤ e)
    (ht : t ≤ 1) (hlt : 1/2 ≤ e → decay f e < t → False) : e*(f+t) ≤ 1 := by
  rcases le_or_gt e (1/2) with hb|hb
  · linarith only [hb,mul_le_mul_of_nonneg_left hf he₀,mul_le_mul_of_nonneg_left ht he₀]
  have h := le_of_not_gt (hlt hb.le)
  have hp : 0 < e := by linarith
  unfold decay at h
  rw [le_sub_iff_add_le,le_div_iff₀ hp] at h
  linarith only [h]

theorem Prefix.cost (h : Prefix T k) (hl : l ≤ k+1) (i)
    (ht : T.D ≤ D) (hq : q ≤ 1) (hq' : q*D ≤ 1) (hs : s ≤ |T.x l i|) :
    T.radAt l i (other i)*(T.radAt l i i+fresh D q s) ≤ 1 := by
  have hd := h.pos.trans_le ht
  apply cost_le (h.width hl _ _).2 (h.width hl _ _).1
    ((min_le_left _ _).trans hq)
  intro he hh
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hh
  have hh' := decay_nonneg (h.width hl i i).2 (h.width hl i (other i)).2 (by linarith)
  have he' := mul_le_mul_of_nonneg_right ht hh'
  have hv := h.aux hl i he
  rw [phi_linear (by linarith only [he',hq',mul_lt_mul_of_pos_left ha hd] :
    T.D*decay (T.radAt l i i) (T.radAt l i (other i)) ≤ 1)] at hv
  rw [lt_div_iff₀ hd,lt_max_iff] at hb
  rcases hb with hb|hb
  · exact hb.not_ge (mul_nonneg hh' hd.le)
  linarith

theorem Prefix.previous_cost (h : Prefix T k) (hl : l ≤ k+1) (i)
    (ht : T.D ≤ D) (hq : q ≤ 1) (hq' : q*D ≤ 1) (hm : m ≤ |T.D*T.x l i|) :
    T.radAt l i (other i)*(T.radAt l i i+earlier D q m) ≤ 1 := by
  have hd := h.pos.trans_le ht
  have hc := h.cost hl i ht hq hq' le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (h.width hl _ _).1) hc
  apply min_le_min le_rfl
  rw [abs_mul,abs_of_pos h.pos] at hm
  rw [div_le_div_iff₀ (sq_pos_of_pos hd) hd,pow_two,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd.le
  rw [max_le_iff]
  exact ⟨mul_nonneg (le_max_left _ _) hd.le,by
    linarith only [hm,mul_le_mul_of_nonneg_right ht (abs_nonneg (T.x l i)),
      mul_le_mul_of_nonneg_right (le_max_right 0 (|T.x l i|-1)) hd.le]⟩

theorem Data.old_cost (h : Data p) (ht : p.D ≤ D) (hq : q ≤ 1) (hq' : q*D ≤ 1)
    (hm : m ≤ p.m) (hn : r ≤ p.nMag) :
    e₀ p*(f₀ p+earlier D q m) ≤ 1 ∧ h₀ p*(g₀ p+earlier D q r) ≤ 1 := by
  have hj := h.prefix.previous_cost (show p.t-1 ≤ p.t+1 by omega) p.j ht hq hq' hn
  rw [show other p.j=p.i from twice p.i] at hj
  exact ⟨h.prefix.previous_cost (by omega) p.i ht hq hq' hm,hj⟩

