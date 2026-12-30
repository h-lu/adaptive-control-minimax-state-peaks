module

public import PeakReview.Proofs.StepMode

/-! Unfolding the two memory updates along the one fixed-plant trajectory. -/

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

def mem (r : Run) (t : ℕ) :=
  memory r.D (onlineStep r.large r.D) (path r.K r.A r.w 0 t)
def mode (r : Run) (t : ℕ) := choose r.large r.D (r.atTime t) (r.x (t+1))
def recent (r : Run) (t : ℕ) :=
  if r.bounded then readRows (lastTwo r.D (mem r t) (r.x (t+1)))
  else full (r.atTime t) (r.x (t+1))
def kept (r : Run) (t : ℕ) :=
  if r.bounded then readRows (recordStep (mem r t) (r.x (t+1))).files
  else full (r.atTime t) (r.x (t+1))
def selected (r : Run) (t : ℕ) (force : Bool) :=
  if r.bounded then readRows (selectFiles r.D (mem r t) (r.x (t+1)) force)
  else switchedRows r.D (recent r t) (r.atTime t) (r.x (t+1)) force

theorem pos (hr : r.valid) : 0 < r.D := by
  have h := hr.1
  split at h <;> linarith

theorem lower (hr : r.valid) : 4/3 ≤ r.D := by
  have h := hr.1
  split at h <;> linarith

theorem zero (r : Run) : r.atTime 0 = startBook r.D 0 := by
  unfold Run.atTime Run.snapshot
  split
  · exact reset_eq _ _
  rfl

theorem mem_next (r : Run) (t : ℕ) :
    mem r (t+1) = onlineStep r.large r.D (mem r t) (r.x (t+1)) := by
  rw [mem,path_succ,current (path_ne _ _ _ _ _)]
  rfl

theorem of_stored (hb : r.bounded = true) (t : ℕ) : r.atTime t = decode (mem r t) := by
  rw [Run.atTime,Run.snapshot,ite_eq_left hb];rfl

theorem of_full (hb : r.bounded = false) (t : ℕ) :
    r.atTime t = completeBook r.large r.D (path r.K r.A r.w 0 t) := by
  rw [Run.atTime,Run.snapshot,hb];rfl

theorem full_next (hb : r.bounded = false) (t : ℕ) :
    r.atTime (t+1) = completeStep r.large r.D (r.atTime t) (r.x (t+1)) := by
  rw [of_full hb,of_full hb,path_succ,completeBook,List.drop_append_of_le_length
    (List.length_pos_iff.mpr (path_ne _ _ _ _ _)),List.foldl_append]
  rfl

theorem forward (r : Run) (t : ℕ) :
    r.atTime (t+1) = output r.D (r.atTime t).z (r.x (t+1)) (recent r t) (kept r t)
      (selected r t) (mode r t) := by
  cases hb : r.bounded with
  | true =>
    rw [of_stored hb,mem_next,stored_eq,mode,of_stored hb]
    unfold selected
    simp only [recent,kept,hb,ite_true]
    rfl
  | false =>
    rw [full_next hb,complete_eq]
    unfold selected
    simp only [recent,kept,hb,Bool.false_eq_true,ite_false]
    rfl

theorem at_z (r : Run) (t : ℕ) : (r.atTime t).z = r.x t := by
  cases t
  · rw [zero];rfl
  rw [forward,out_z]

theorem advance (r : Run) (t : ℕ) :
    r.atTime (t+1) = output r.D (r.x t) (r.x (t+1)) (recent r t) (kept r t)
      (selected r t) (mode r t) := by rw [forward,at_z]

theorem trajectory (r : Run) (t : ℕ) :
    r.x (t+1) = r.A *ᵥ r.x t + (r.atTime t).u + r.w t := state_succ ..

theorem plays (hr : r.valid) (t : ℕ) :
    ‖r.x (t+1)-(r.A *ᵥ r.x t + (r.atTime t).u)‖ ≤ 1 := by
  rw [trajectory,add_sub_cancel_left];exact hr.2.2 t

