module

public import PeakReview.Proofs.SupportOrder

/-! Bounds on the sampled projections, supports and individual coordinate numerators. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


theorem boxCap (P : Ray) (hx : 0 ≤ P.x.hi) (hy : 0 ≤ P.y.hi)
    (ha : k ≤ N₀) (hb : j ≤ N₀) :
    roundUp (k*P.x.hi+j*P.y.hi) N₀ ≤ P.x.hi+P.y.hi := by
  apply (up_mono (by decide : 0 < N₀)
    (add_le_add (mul_le_mul_of_nonneg_right ha hx) (mul_le_mul_of_nonneg_right hb hy))).trans
  rw [← mul_add,mul_comm N₀,roundUp,← neg_mul,Int.mul_ediv_cancel _ (by decide),neg_neg]

namespace Small
variable (h : Small i c t u)
include h

theorem g_upper : u.S.w.g ≤ N₀ := h.gm.trans (min_le_left ..)

theorem h_upper : u.h ≤ u.S.q.hi := h.hdef.trans_le (min_le_left ..)
theorem j_upper : u.j ≤ u.S.q.hi := h.jdef.trans_le (min_le_left ..)

theorem mr_nonneg : 0 ≤ u.S.w.mr := by
  have := Int.ediv_le_self 2 h.projZ.1
  exact sub_nonneg.mpr (this.trans h.gm)

theorem hr_nonneg : 0 ≤ u.hr := by
  have := Int.ediv_le_self 2 h.projV.1
  exact sub_nonneg.mpr (this.trans h.hr)

theorem one_top : u.S.w.v.x.hi ≤ u.S.w.top := by
  have hx := h.viewZ.x.hi
  have hy := h.viewZ.y.hi
  apply h.vmax.trans
  unfold limitV Base.top
  split
  · have ha : u.S.w.A ≤ N₀ := sub_le_self _ (Int.ediv_nonneg h.actA.lo (by decide))
    have hb : u.S.w.B ≤ N₀ := sub_le_self _ (Int.ediv_nonneg h.actB.lo (by decide))
    have := boxCap _ hx hy ha hb
    have := h.projZ.1; omega
  have := boxCap _ hx hy (sub_le_self N₀ h.actA.lo) (sub_le_self N₀ h.actB.lo)
  have := h.projZ.1; omega

theorem vbox : (c 2).hi ≤ N₀+(c 0).hi+(c 1).hi+50 ∧
    (c 3).hi ≤ N₀+(c 0).hi+(c 1).hi+50 := by
  have hx : (c 0).hi ≥ u.S.w.z.x.hi := h.zs.1.2
  have hy : (c 1).hi ≥ u.S.w.z.y.hi := h.zs.2.1.2
  have hl : (c 2).lo ≤ u.S.w.v.x.hi := (h.within 2).1.trans (h.within 2).2.1
  have hr : (c 3).lo ≤ u.S.w.v.y.hi := (h.within 3).1.trans (h.within 3).2.1
  have hw : (c 2).hi-(c 2).lo ≤ 50 := tiny_coords h.thin 2
  have hw' : (c 3).hi-(c 3).lo ≤ 50 := tiny_coords h.thin 3
  have hv := h.one_top; have hn := h.wmax
  unfold Base.top at hv hn; omega

theorem xbox : (c 4).hi ≤ u.S.q.hi+(c 2).hi+(c 3).hi+50 ∧
    (c 5).hi ≤ u.S.q.hi+(c 2).hi+(c 3).hi+50 := by
  have hx : (c 2).hi ≥ u.S.w.v.x.hi := h.vs.1.2
  have hy : (c 3).hi ≥ u.S.w.v.y.hi := h.vs.2.1.2
  have hl : (c 4).lo ≤ u.x.x.hi := (h.within 4).1.trans (h.within 4).2.1
  have hr : (c 5).lo ≤ u.x.y.hi := (h.within 5).1.trans (h.within 5).2.1
  have hw : (c 4).hi-(c 4).lo ≤ 50 := tiny_coords h.thin 4
  have hw' : (c 5).hi-(c 5).lo ≤ 50 := tiny_coords h.thin 5
  have hu : u.S.one.first ≤ u.S.w.v.x.hi+u.S.w.v.y.hi := first_simple _
  have hv : u.S.one.second ≤ u.S.w.v.x.hi+u.S.w.v.y.hi := second_simple _
  have := h.first; have := h.second; have := h.projV.1;omega

theorem VZmax : ((c 2).hi:ℝ) ≤ M₀+zlen c+50 ∧ ((c 3).hi:ℝ) ≤ M₀+zlen c+50 := by
  unfold zlen
  rw [← add_assoc]
  exact ⟨by exact_mod_cast h.vbox.1,by exact_mod_cast h.vbox.2⟩

theorem XVmax : ((c 4).hi:ℝ) ≤ 786432+vlen c+50 ∧ ((c 5).hi:ℝ) ≤ 786432+vlen c+50 := by
  have := h.xbox
  have hq : u.S.q.hi ≤ 786432 := h.qrange.2.2
  have h₁ : (c 4).hi ≤ 786432+(c 2).hi+(c 3).hi+50 := by omega
  have h₂ : (c 5).hi ≤ 786432+(c 2).hi+(c 3).hi+50 := by omega
  unfold vlen
  rw [← add_assoc]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem s_upper : (u.s:ℝ) ≤ (u.S.q.lo:ℝ)*u.S.q.lo/M₀ + 32 := by
  have hq : u.S.q.hi ≤ 786432 := h.qrange.2.2
  have hq' := h.qrange.2.1
  have hw := h.qgap
  have hx : (u.S.q.hi:ℝ)*u.S.q.hi ≤ u.S.q.lo*(u.S.q.lo:ℝ)+31457280 := by
    have he : (u.S.q.hi-u.S.q.lo)*(u.S.q.hi+u.S.q.lo) ≤ (20:ℤ)*1572864 := by
      apply mul_le_mul hw (by omega) (by have := h.qrange;unfold tScale at *;omega) (by decide)
    exact_mod_cast (show u.S.q.hi*u.S.q.hi ≤ u.S.q.lo*u.S.q.lo+31457280 by linarith)
  have ht := (Int.cast_le (R := ℝ) |>.mpr h.hs).trans (upScale _)
  rw [Int.cast_mul] at ht
  linarith only [ht,hx]

