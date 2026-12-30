module

public import PeakReview.Proofs.MixedLate

/-! A comparison with the final two acceptance branches, using the stored projection bounds. The determinant may close the cell before either support is needed. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def downHalf (x : ℕ) := scale -ₙ (x /ₙ 2)

def stop (m : Data) (d : ℕ) (p t : Duo) (s u : Bool) :=
  let det := projectDet scale p t m.a m.b m.r.h m.g.h (det0 p t s u)
  let G := central scale p t det.h scale scale scale
  let H := central scale p t det.h (downHalf m.g.l) (downHalf m.a.l) (downHalf m.b.l)
  let w := gains scale p t (s == u) det m.a.l m.b.l m.g.l
  !det.good || finish m d (padding scale p) w G H

theorem half_down {x : ℕ} (h : x ≤ scale) : (scale:ℤ) - x / (2:ℤ) = downHalf x := by
  rw [downHalf,cast_sub,cast_div,Nat.cast_ofNat,max_eq_right (by omega)]

def Last (m : Data) (d : ℕ) (V Z : Ray) : Prop :=
  let raw := tightenI mScale V Z m.a.val m.b.val m.r.h m.g.h (crossI 1 V Z)
  let det := absI raw
  ordered raw ∧ Raw m d
    (fromSlabI true mScale V Z det V.x V.y m.a.l m.b.l m.g.l)
    (slabBound mScale mScale V Z det.hi mScale mScale mScale)
    (slabBound mScale mScale V Z det.hi (mScale-m.g.l/2) (mScale-m.a.l/2) (mScale-m.b.l/2))

theorem stop_false {m : Data} {d : ℕ} {p t : Duo} {s u : Bool}
    (hm : m.ok) (ha : m.a.l ≤ scale) (hg : m.g.l ≤ scale) (hp : p.good) (ht : t.good)
    (h : Last m d (p.val s) (t.val u)) :
    stop m d p t s u = false := by
  dsimp only [Last] at h
  rw [scale_eq] at h
  obtain ⟨ho,hf⟩ := h
  obtain ⟨hd,he⟩ := det_val scale p t m.a m.b s u m.r.h m.g.h (det0 p t s u)
    (det0_val hp ht s u) ho
  rw [he,half_down hg,half_down ha,half_down hm.2.2.1] at hf
  rw [show ∀ x : Band, x.val.hi = (x.h:ℤ) from fun _ => rfl,
    central_val scale p t s u scale_pos,central_val scale p t s u scale_pos] at hf
  dsimp only [stop]
  rw [hd,Bool.not_true,Bool.false_or]
  exact finish_no (gains_enough scale_pos p t ht s u _ ha hm.2.2.1 hg) hm hf

