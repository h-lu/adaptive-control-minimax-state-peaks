module

public import PeakReview.Proofs.LanePack

/-! One combined step on both children of each input. If an input contains a failure path, at least one open output is still on such a path. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp BatchOp

variable {i : Fin 32} {c t : Cell 9} {j : ℕ}


variable {s : Words}

def merge (a b : Number n) : Number (n+n) :=
  Number.field (n+n) (twoWords n a.raw b.raw)

def joinBands (a b : Nine n) : Nine (n+n) := fun k =>
  ⟨merge (a k).lo (b k).lo,merge (a k).hi (b k).hi⟩

def nextInputs (s : Nine n) : Nine (n+n) := joinBands (split s false) (split s true)

def numberOK (c : Nine n) :=
  (List.finRange 9).all (fun k => (c k).lo.ok && (c k).hi.ok)

theorem number_ok {c : Nine n} (h : numberOK c) (k : Fin 9) : (c k).lo.ok ∧ (c k).hi.ok :=
  Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) k (List.mem_finRange k))

theorem merge_l {a b : Number n} (h : a.ok) (hj : j<n) :
    (merge a b).val j = a.val j := by
  change ↑(read (twoWords n a.raw b.raw) j) - (U:ℤ) = _
  rw [two_read,ite_eq_left hj,(a.valid h).val _ hj]

theorem merge_r {a b : Number n} (h : b.ok) (hj : j<n) :
    (merge a b).val (n+j) = b.val j := by
  change ↑(read (twoWords n a.raw b.raw) (n+j)) - (U:ℤ) = _
  rw [two_read,ite_eq_right (by omega),Nat.add_sub_cancel_left,(b.valid h).val _ hj]

theorem join_left {a b : Nine n} (h : numberOK a) (hj : j<n) :
    read9 (joinBands a b) j = read9 a j := by
  funext k
  rw [read9,joinBands,band_get,merge_l (number_ok h k).1 hj,
    merge_l (number_ok h k).2 hj];rfl

theorem join_right {a b : Nine n} (h : numberOK b) (hj : j<n) :
    read9 (joinBands a b) (n+j) = read9 b j := by
  funext k
  rw [read9,joinBands,band_get,merge_r (number_ok h k).1 hj,
    merge_r (number_ok h k).2 hj];rfl

def parentOK (s : Nine n) :=
  (splitOK s).all && numberOK (split s false) && numberOK (split s true)

def Travels (i : Fin 32) (s : Output n) : Prop :=
  ∃ j, j<n ∧ s.ok.val j ∧ Depth.Risk i (read9 s.cells j)

theorem travel_of_open (hi : i.val/8=1 ∨ i.val/8=2) {a : Nine n}
    (hj : j<n) (he : termContract i (read9 a j) = some t) (hr : Depth.Risk i t) :
    Travels i (step i a) := by
  obtain ⟨h,hc⟩ := step_open hi he
  refine ⟨j,hj,h,?_⟩
  rw [hc]
  exact hr

theorem child_path (hi : i.val/8=1 ∨ i.val/8=2) {a : Nine n}
    (h : parentOK a) (hj : j<n) (hr : Depth.Risk i (read9 a j)) :
    Travels i (step i (nextInputs a)) := by
  simp only [parentOK,Bool.and_eq_true] at h
  obtain ⟨y,he,hy⟩ := hr.next (split_ok a ((splitOK a).every h.1.1 hj))
  rcases he with h₁|h₂
  · rw [←join_left (b := split a true) h.1.2 hj] at h₁
    exact travel_of_open hi (by omega : j<n+n) h₁ hy
  rw [←join_right (a := split a false) h.2 hj] at h₂
  exact travel_of_open hi (by omega : n+j<n+n) h₂ hy

