module

public import PeakReview.Proofs.CapX

/-! The two last determinants use only the original widths and the capped X. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal Cuts
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

namespace Last

structure Valid (U : Last) (H : Later) : Prop where
  stage : U.S.Valid H
  hx : rayIn N₀ U.x H.x
  h₁ : (N₀:ℝ)*widthV H 0 ≤ U.h
  h₂ : (N₀:ℝ)*widthV H 1 ≤ U.j
  hs : (U.s:ℝ) ≤ N₀*H.s

namespace Valid
variable {U : Last} (h : U.Valid H)
include h

theorem base : U.S.w.Valid H := h.stage.base
theorem realData : Data U.S.w.d H := h.stage.realData

theorem r_hi : (N₀:ℝ)*H.r ≤ U.h :=
  (mul_le_mul_of_nonneg_left (laterWidths _ _ h.base.domain).2.1 (num tpos).le).trans h.h₁

theorem guard_last : U.S.r ≤ U.h ∧ 0 ≤ U.j ∧ U.s ≤ U.S.q2 := by
  have he := h.realData.width_v 1 _ h.realData.member _ h.realData.member
  exact ⟨Int.cast_le.mp (h.stage.r.trans h.r_hi),up_nonneg tpos
    ((div_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans he) h.h₂,
    Int.cast_le.mp (h.hs.trans h.stage.s_hi)⟩

theorem det_z :
    holdsI N₀ U.xz (cross (front U.x H.x) (front U.S.w.z H.z)) ∧
    magIn N₀ U.two.det |cross H.x H.z| :=
  det_one h.hx h.base.hz h.base.ha h.base.hb h.stage.s_hi h.stage.g_hi

theorem det_v :
    holdsI N₀ U.xv (cross (front U.x H.x) (front U.S.w.v H.v)) ∧
    magIn N₀ (absI U.xv) |cross H.x H.v| :=
  det_one h.hx h.base.hv h.base.ha h.base.hb h.stage.s_hi h.r_hi

theorem two_valid : U.two.Valid H H.x :=
  ⟨h.base,h.hx,h.det_z.2,(box_limits h.base.domain).2⟩

theorem f_member : sep 1 H.p H.u ∈ difference H .star :=
  signed_member abs_one (h.realData.active_sub _ h.realData.center)
    (h.realData.active_sub _ h.realData.lower.1) (fun _ => rfl)

theorem g_member : sep 1 H.l H.k ∈ difference H .second :=
  signed_member abs_one h.realData.single_l (h.realData.active_sub _ h.realData.upper.1)
    (by simp)

theorem f_v : (N₀:ℝ)*|sep 1 H.p H.u ⬝ᵥ H.v| ≤ U.hr := by
  rw [signed_value abs_one]
  have he := (laterWidths _ _ h.base.domain).2.2.2.2.1
  exact (mul_le_mul_of_nonneg_left he (num tpos).le).trans
    (diff_up h.h₁ (by linarith only [half_down h.stage.r]))

theorem g_v : (N₀:ℝ)*|sep 1 H.l H.k ⬝ᵥ H.v| ≤ U.j := by
  rw [signed_value abs_one]
  have he := (laterWidths _ _ h.base.domain).2.2.2.2.2.1
  exact (mul_le_mul_of_nonneg_left he (num tpos).le).trans h.h₂

