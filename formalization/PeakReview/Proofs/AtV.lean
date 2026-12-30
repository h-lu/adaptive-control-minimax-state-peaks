module

public import PeakReview.Proofs.LaterPlan

/-! The saved determinant and the three bounds at the second evaluation vector. -/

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

theorem det_one (hv : rayIn N₀ P v) (hz : rayIn N₀ Q z) (ha : magIn N₀ X a) (hb : magIn N₀ Y b)
    (hr : (N₀:ℝ)*|planePair a b ⬝ᵥ v| ≤ r) (hg : (N₀:ℝ)*|planePair a b ⬝ᵥ z| ≤ g) :
    let raw := tightenI 1 P Q X Y r g (crossI N₀ P Q)
    holdsI N₀ raw (cross (front P v) (front Q z)) ∧ magIn N₀ (absI raw) |cross v z| := by
  simpa only [mul_one,Int.ediv_one] using det_cuts tpos (d := 1) (.inr rfl) hv hz ha hb hr hg

namespace Stage

structure Valid (S : Stage) (H : Later) : Prop where
  base : S.w.Valid H
  q : holdsI N₀ S.q H.q
  lo : N₀/4 ≤ S.q.lo
  r : (S.r:ℝ) ≤ N₀*H.r

namespace Valid
variable {S : Stage} (h : S.Valid H)
include h

theorem realData : Data S.w.d H := h.base.realData

theorem r_hi : (N₀:ℝ)*H.r ≤ S.q.hi :=
  (mul_le_mul_of_nonneg_left h.realData.rq (num tpos).le).trans h.q.2

theorem g_hi : (N₀:ℝ)*H.g ≤ S.w.m := h.base.g_hi

theorem s_hi : (N₀:ℝ)*H.s ≤ S.q2 :=
  (mul_le_mul_of_nonneg_left h.realData.s (num tpos).le).trans (square_up tpos h.realData.qpos.le h.q.2)

theorem saved :
    holdsI N₀ S.vz (cross (front S.w.v H.v) (front S.w.z H.z)) ∧
    magIn N₀ S.one.det |cross H.v H.z| :=
  det_one h.base.hv h.base.hz h.base.ha h.base.hb h.r_hi h.g_hi

theorem one_valid : S.one.Valid H H.v :=
  ⟨h.base,h.base.hv,h.saved.2,(box_limits h.base.domain).1⟩

theorem first : (N₀:ℝ)*radiusV H 0 ≤ S.one.first :=
  Panel.Valid.radius_hi (I₀ := .first) h.realData (by decide) (fun hf => h.one_valid.first_hi hf)

theorem second : (N₀:ℝ)*radiusV H 1 ≤ S.one.second :=
  Panel.Valid.radius_hi (I₀ := .second) h.realData (by decide) (fun hf => h.one_valid.second_hi hf)

theorem star : (N₀:ℝ)*(|H.x 0|-H.q+3*H.r/2) ≤ S.one.star := by
  obtain ⟨f,_,_,hω,_,hl,_⟩ := (terminalPair _ _ h.base.domain).1
  exact (mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (num tpos).le).trans
    (h.one_valid.star_hi hω)

