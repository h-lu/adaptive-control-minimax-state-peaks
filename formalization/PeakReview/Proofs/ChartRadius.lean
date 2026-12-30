module

public import PeakReview.Proofs.ChartBounds

/-! Recover both actual prediction radii from the three ordered ratio cases. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Chart

variable {v : Chart} {g : ZoneFamily} {l : Fin 2} {r w : ℝ}

open Slice

def interval (v : Chart) (r : ℝ) := values 1 v.k v.p r v.X (v.Y/v.k) 0
def smaller (v : Chart) (r : ℝ) :=
  values (1-|v.a|) (v.k-v.u) (v.p-v.diff) r v.X (v.Y/v.k) 0

def n₀ (v : Chart) (r : ℝ) := min (2*v.p) (v.total-|r|)
def m₀ (v : Chart) (r : ℝ) := min (2*v.k) (v.total-|r|)
def high₀ (v : Chart) (r : ℝ) := min (min 2 (2*(v.p+v.k))) (v.total-|r|)

theorem span_p (h : Bounds v) (r : ℝ) : span v.p (1+v.k) r = v.n₀ r := by
  rw [span,n₀,total,min_eq_left (show 2*v.p ≤ 2*(1+v.k) by linarith [h.p₁,h.k₀]),
    add_comm v.p (1+v.k)]

theorem span_k (h : Bounds v) (r : ℝ) : span v.k (1+v.p) r = v.m₀ r := by
  rw [span,m₀,total,min_eq_left (show 2*v.k ≤ 2*(1+v.p) by linarith [h.k₁,h.p]),
    show v.k+(1+v.p) = 1+v.k+v.p by ring]

theorem span_one (v : Chart) (r : ℝ) : span 1 (v.k+v.p) r = v.high₀ r := by
  rw [span,high₀,total,mul_one,←add_assoc,add_comm v.p v.k]

theorem radius (h : Bounds v) (hk : 0 < v.k) (hn : (v.interval r).Nonempty) :
    rad (v.interval r) =
      (if v.order = 2 then v.high₀ r-v.m₀ r else v.n₀ r)*v.X/2 +
      (if v.order = 1 then v.high₀ r-v.n₀ r else v.m₀ r)*(v.η/v.k)/2 := by
  rcases show v.order = 0 ∨ v.order = 1 ∨ v.order = 2 by omega with ho|ho|ho
  · obtain ⟨ha,hb,he⟩ := order_zero h hk ho
    rw [interval,swap] at hn ⊢
    rw [Slice.radius ha hb hn,he,add_comm v.k 1,span_p h,span_k h]
    simp [ho];ring
  · obtain ⟨ha,hb,he⟩ := order_one h hk ho
    rw [interval] at hn ⊢
    rw [Slice.radius ha hb hn,span_one,span_p h,←he]
    simp [ho];ring
  obtain ⟨ha,hb,he⟩ := order_two h hk ho
  rw [interval,last] at hn ⊢
  rw [Slice.radius ha hb hn,add_comm v.p v.k,span_one,span_k h,←he]
  simp [ho];ring

theorem radius_eq (h : Bounds v) (hk : 0 < v.k) (hn : (v.interval r).Nonempty)
    (he : v.data.response i = |r|) (g : ZoneFamily) (l : Fin 2) :
    sectionRadius (v.key g l) v.data i = rad (v.interval r) := by
  rw [radius h hk hn,sectionRadius,eta,he]
  change (if v.order = 2 then v.high₀ r-v.m₀ r else v.n₀ r)*v.x/(2*v.p) +
    (if v.order = 1 then v.high₀ r-v.n₀ r else v.m₀ r)*v.η/(2*v.k) = _
  unfold X
  ring

