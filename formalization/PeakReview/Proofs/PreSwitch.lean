module

public import PeakReview.Proofs.ModeMemory

/-! Before centering, the newest strip is obtained from a zero action. -/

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

theorem pre_box (hn : (r.atTime t).phase ≠ .centering) (i) :
    (r.atTime t).F i ⊆ box 2 r.D := by
  induction t with
  | zero => rw [zero];exact Set.Subset.rfl
  | succ t ih =>
    rw [phase] at hn
    rw [advance]
    have aux (hh : (r.atTime t).phase ≠ .centering) : recent r t i ⊆ box 2 r.D := by
      unfold recent
      split
      · exact fun _ hp j => abs_le.mpr (hp.1 j)
      exact fun _ hp => ih hh hp.1
    cases he : mode r t <;> rw [he] at hn <;> try contradiction
    · exact Set.Subset.rfl
    · exact aux (passes he).2.1
    exact aux (passes he).2.1

theorem recent_box (hn : (r.atTime t).phase ≠ .centering) (i) : recent r t i ⊆ box 2 r.D := by
  unfold recent
  split
  · exact fun _ hp j => abs_le.mpr (hp.1 j)
  exact fun _ hp => pre_box hn i hp.1

theorem wait_eq (hw : (r.atTime t).phase = .waiting) :
    (r.atTime t).u = 0 ∧ (r.atTime t).G = 0 := by
  cases t
  · rw [zero];exact ⟨rfl,rfl⟩
  rw [phase] at hw
  rw [advance]
  cases he : mode r _ <;> rw [he] at hw <;> try contradiction
  all_goals exact ⟨rfl,rfl⟩

theorem no_flag (r : Run) (t : ℕ) : (r.atTime t).phase ≠ .correctedOnce := by
  cases t
  · rw [zero];exact Phase.noConfusion
  rw [phase];cases mode r _ <;> simp [resulting]

theorem was_waiting (hn : (r.atTime t).phase ≠ .centering) (hd : (r.atTime t).phase ≠ .delayed) :
    (r.atTime t).phase = .waiting := by
  have hf := no_flag r t
  cases he : (r.atTime t).phase <;> first | rfl | contradiction

theorem was_delayed (hd : (r.atTime (t+1)).phase = .delayed) : mode r t = .delay := by
  rw [phase] at hd
  cases he : mode r t <;> rw [he] at hd <;> contradiction

theorem medium_wait (hm : r.large = false) (hn : (r.atTime t).phase ≠ .centering) :
    (r.atTime t).phase = .waiting := by
  apply was_waiting hn
  intro hd
  cases t
  · rw [zero] at hd;contradiction
  exact Bool.false_ne_true (hm.symm.trans (passes (was_delayed hd)).1)

theorem large_wait (hl : r.large = true) (hw : (r.atTime t).phase = .waiting) :
    ‖r.x t‖ ≤ 1 := by
  cases t with
  | zero => rw [Run.x,state_zero,norm_zero];exact zero_le_one
  | succ t =>
    rw [phase] at hw
    cases he : mode r t <;> rw [he] at hw <;> try contradiction
    · exact (passes he).2
    exact (Bool.false_ne_true ((passes he).1.symm.trans hl)).elim

theorem zero_before (h : mode r t = .wait ∨ mode r t = .delay) : (r.atTime t).phase = .waiting := by
  rcases h with h|h
  · exact medium_wait (passes h).1 (passes h).2.1
  exact was_waiting (passes h).2.1 (passes h).2.2.1

theorem pre_strip (h : mode r t = .wait ∨ mode r t = .delay) (hp : p ∈ last r (t+1) i) :
    |p ⬝ᵥ r.x t-r.x (t+1) i| ≤ 1 := by
  have hu := (wait_eq (zero_before h)).1
  unfold last at hp
  split at hp
  next hb =>
    change inside _ _ at hp
    rw [mem_move hb] at hp
    have hh : inside (seen (mem r t).z (r.x (t+1) i-(mem r t).u i)) p := by
      rcases h with he|he <;> rw [he] at hp <;> exact hp
    rw [mem_z hb,mem_u hb,hu,Pi.zero_apply,sub_zero] at hh
    exact seen_iff.mp hh
  next hb =>
    rw [advance] at hp
    have hh : p ∈ recent r t i := by rcases h with he|he <;> rw [he] at hp <;> exact hp
    have he := (recently hh).2
    rw [strip,hu,sub_zero] at he
    exact he

