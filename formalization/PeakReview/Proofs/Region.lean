module

public import PeakReview.Proofs.RunRows

/-! Enclosing an entire centering period in the same row rectangles. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

def rectangle (f : File) : Set Point := Set.Icc f.lo f.hi

def region (r : Run) (t : ℕ) (i : Fin 2) : Set Point :=
  if r.bounded then rectangle ((mem r t).files i) else (r.atTime t).F i

theorem region_convex (hr : r.valid) (t : ℕ) (i) : Convex ℝ (region r t i) := by
  unfold region
  split
  · exact convex_Icc _ _
  exact (shapes hr t i).2

theorem region_sub (r : Run) (t : ℕ) (i) : (r.atTime t).F i ⊆ region r t i := by
  unfold region
  split
  next hb =>
    rw [mem_rows hb]
    exact fun _ hp => ⟨fun k => (hp.1 k).1,fun k => (hp.1 k).2⟩
  exact Set.Subset.rfl

theorem complete_follow (hb : r.bounded = false) (h : mode r t = .follow) :
    (r.atTime (t+1)).F = update (r.atTime t).F (r.x t) (r.x (t+1)-(r.atTime t).u) := by
  rw [advance,h]
  change kept r t = _
  rw [kept,hb,full,at_z];rfl

theorem region_next (h : mode r t = .follow) (i) : region r (t+1) i ⊆ region r t i := by
  unfold region
  cases hb : r.bounded
  · rw [complete_follow hb h];exact fun _ hp => hp.1
  rw [follow_record hb h]
  exact Set.Subset.rfl

theorem region_later (hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering)
    (ht : t ∈ Set.Icc k l) (i) : region r t i ⊆ region r k i := by
  obtain ⟨hk,hl⟩ := ht
  induction t,hk using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ t ht ih =>
    exact Set.Subset.trans (region_next (next_center (hc t ⟨ht,by omega⟩)
      (hc (t+1) ⟨by omega,hl⟩)) i) (ih (by omega))

theorem file_pick_box (D : ℝ) (M : Memory) (v : Point) (force : Bool) (i : Fin 2) :
    ∃ c, ∀ p ∈ rectangle (selectFiles D M v force i), p-c ∈ box 2 D := by
  unfold selectFiles
  split
  · exact ⟨D • M.G i,fun p hp => (file_box D _ p).mp fun j => ⟨hp.1 j,hp.2 j⟩⟩
  exact ⟨0,fun p hp => by rw [sub_zero];exact fun j => abs_le.mpr ⟨hp.1 j,hp.2 j⟩⟩

theorem enclosed (hr : r.valid) (hc : (r.atTime t).phase = .centering) (i) :
    ∃ c, ∀ p ∈ region r t i, p-c ∈ box 2 r.D := by
  induction t with
  | zero => rw [zero] at hc;contradiction
  | succ t ih =>
    rw [phase] at hc
    cases he : mode r t <;> rw [he] at hc <;> try contradiction
    · obtain ⟨c,hc⟩ := ih (passes he).1
      exact ⟨c,fun p hp => hc p (region_next he i hp)⟩
    rename_i force
    unfold region
    split
    next hb =>
      rw [mem_move hb,he]
      exact file_pick_box r.D (mem r t) (r.x (t+1)) force i
    rw [advance,he]
    have hn := pick_prior he
    exact ⟨r.D • (r.atTime t).G i,fun _ hp =>
      ((slice_iff hr hn).mp ((within hr hn force i).2 hp)).1⟩

theorem surround (hr : r.valid) (hk : k ≤ l)
    (hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering) (i) :
    ∃ c, ∀ p ∈ r.hull k l i, p-c ∈ box 2 r.D := by
  obtain ⟨c,hh⟩ := enclosed hr (hc _ ⟨le_rfl,hk⟩) i
  have hs : r.hull k l i ⊆ region r k i :=
    hull_sub (F := fun j => (r.atTime j).F) (region_convex hr k i)
      fun j hj => Set.Subset.trans (region_sub r j i) (region_later hc hj i)
  exact ⟨c,fun p hp => hh p (hs hp)⟩

