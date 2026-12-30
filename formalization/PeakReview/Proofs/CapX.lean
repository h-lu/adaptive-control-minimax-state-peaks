module

public import PeakReview.Proofs.AtV

/-! Both component caps and the idle bias branch at the third evaluation vector. -/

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

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

namespace Stage.Valid
variable {S : Stage} (h : S.Valid H)
include h

theorem first_cap (hx : rayIn N₀ P H.x) :
    magIn N₀ (S.firstCap P) |H.x 0| ∧ sub P.x (S.firstCap P) := by
  unfold firstCap
  split
  · exact ⟨hx.2.1,sub.refl _⟩
  next hd =>
    have he := ((laterWidths _ _ h.base.domain).2.2.2.2.2.2 hd).2
    have hu := (h.one_valid.paired hd).2.2
    exact ⟨cap_mag hx.2.1 ((mul_le_mul_of_nonneg_left he (num tpos).le).trans
      (sum_up (diff_up h.q.2 h.r) hu)),sub.cap _ _⟩

theorem cap_x (hx : rayIn N₀ P H.x) : rayIn N₀ (S.capX P) H.x ∧ raySub P (S.capX P) := by
  obtain ⟨_,_,h₁,h₂,_⟩ := laterWidths _ _ h.base.domain
  obtain ⟨hi,hs⟩ := h.first_cap hx
  have hu : (N₀:ℝ)*|H.x 0| ≤ ((S.one.star+S.q.hi-3*S.r/2:ℤ):ℝ) := by
    rw [Int.cast_sub,Int.cast_add]
    linarith only [h.star,h.q.2,three_down h.r]
  have hv : (N₀:ℝ)*|H.x 0| ≤ ((S.one.first+S.q.hi-2*S.r:ℤ):ℝ) := by
    push_cast
    linarith only [h.first,h.q.2,h.r,mul_le_mul_of_nonneg_left h₁ (num tpos).le]
  have hw : (N₀:ℝ)*|H.x 1| ≤ ((S.one.second+S.q.hi:ℤ):ℝ) := by
    rw [Int.cast_add]
    linarith only [h.second,h.q.2,mul_le_mul_of_nonneg_left h₂ (num tpos).le]
  exact ⟨⟨hx.1,cap_mag hi (min_up hu hv),cap_mag hx.2.2 hw⟩,
    hs.trans (sub.cap ..),sub.cap ..,rfl⟩

theorem cap_width (hi : (k:ℝ) ≤ N₀*|H.x j|) (hw : (N₀:ℝ)*radiusV H j ≤ m) :
    (N₀:ℝ)*widthV H j ≤ ((min S.q.hi (roundUp (m+S.q.hi-k) 2):ℤ):ℝ) := by
  rw [widthV,mul_min_of_nonneg _ _ (num tpos).le,Int.cast_min,add_comm H.q]
  exact min_le_min h.q.2 (half_up (diff_up (sum_up hw h.q.2) hi))

theorem width₁_hi (hx : rayIn N₀ P H.x) : (N₀:ℝ)*widthV H 0 ≤ S.width₁ P :=
  h.cap_width hx.2.1.2.1 h.first

theorem width₂_hi (hx : rayIn N₀ P H.x) : (N₀:ℝ)*widthV H 1 ≤ S.width₂ P :=
  h.cap_width hx.2.2.2.1 h.second

theorem guard_v : S.w.g ≤ S.w.m ∧ 0 ≤ S.w.n₂ ∧ S.r ≤ S.q.hi :=
  ⟨h.base.width_guard.1,h.base.width_guard.2,Int.cast_le.mp (h.r.trans h.r_hi)⟩

theorem guard_x (hx : rayIn N₀ P H.x) : (S.projX P:ℝ) ≤ N₀*H.s :=
  (projection tpos hx h.base.ha h.base.hb h.s_hi).2.1

