module

public import PeakReview.Proofs.RunHulls

/-! The regressor preceding a centering block is still tested throughout that block. -/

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

theorem centering_start (hc : (r.atTime (t+1)).phase = .centering) :
    mode r t = .follow ∨ ∃ force, mode r t = .pick force := by
  by_cases h : (r.atTime t).phase = .centering
  · exact .inl (next_center h hc)
  exact .inr (switch_pick ⟨Nat.zero_lt_succ _,h,hc⟩)

theorem pick_first (D : ℝ) (M : Memory) (v : Point) (force : Bool) (i) :
    (selectFiles D M v force i).first = seen M.z (v i-M.u i) := by
  unfold selectFiles;split <;> rfl

theorem newest_strip (hr : r.valid) (hc : (r.atTime (t+1)).phase = .centering)
    (hp : p ∈ last r (t+1) i) : strip r t i p := by
  rcases centering_start hc with h|⟨force,h⟩
  · unfold last at hp
    split at hp
    next hb =>
      have hf := retained hr t
      rw [mem_rows hb] at hf
      change inside _ _ at hp
      rw [follow_record hb h] at hp
      have hs := ((newest _ _ _ _ (pop_of_fits hf i)).mp hp).2
      rw [mem_z hb,mem_u hb] at hs
      exact hs
    next hb =>
      rw [complete_follow (by simpa using hb) h] at hp
      exact hp.2
  unfold last at hp
  split at hp
  next hb =>
    change inside _ _ at hp
    rw [mem_move hb,h] at hp
    change inside (selectFiles _ _ _ _ _).first _ at hp
    rw [pick_first,seen_iff,mem_z hb,mem_u hb] at hp
    exact hp
  rw [advance,h] at hp
  have hn := pick_prior h
  exact ((slice_iff hr hn).mp ((within hr hn force i).2 hp)).2

theorem last_two (hl : l ≤ k+2)
    (hc : ∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering)
    (ht : t ∈ Set.Icc k l) (hp : p ∈ (r.atTime t).F i) : p ∈ last r k i := by
  cases hb : r.bounded
  · exact last_sub _ _ _ (full_sub hb hc ht i hp)
  rw [last,ite_eq_left hb]
  change inside _ _
  rw [mem_rows hb] at hp
  obtain ⟨ht,ht'⟩ := ht
  rcases (by omega : t=k ∨ t=k+1 ∨ t=k+2) with rfl|rfl|rfl
  · exact hp.2.1
  · rw [follow_record hb (maintained hc (t := k) ⟨by omega,by omega⟩)] at hp
    exact hp.2.2.1
  rw [follow_record hb (maintained hc (t := k+1) ⟨by omega,by omega⟩),
    follow_record hb (maintained hc (t := k) ⟨by omega,by omega⟩)] at hp
  exact hp.2.2.2

theorem earlier_strip (hr : r.valid) (hk : 0 < k)
    (hc : ∀ j ∈ Set.Icc k (k+2), (r.atTime j).phase = .centering) (i)
    (hp : p ∈ r.hull k (k+2) i) : strip r (k-1) i p := by
  cases k
  · contradiction
  rename_i k
  refine hull_sub (F := row r) (i := i) (S := {p | strip r k i p})
    (strip_convex _ _ _) ?_ hp
  exact fun t ht _ hf => newest_strip hr (hc _ ⟨le_rfl,by omega⟩) (last_two le_rfl hc ht hf)

