module

public import PeakReview.Proofs.FireHistory

/-! The stored phase flag is equivalent to the absence of any earlier event. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D : ℝ} {x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Fire

open Store Coeff

variable {A : Plant 2} {w : Noise 2} {r u : Tape} {k l t : ℕ} {b : Bool}

def onlineTape (D : ℝ) (step : Step) (A : Plant 2) (w : Noise 2) : Tape :=
  ⟨D,A,w,pos D step A w,saved D step A w⟩

def flag (D : ℝ) (A : Plant 2) (w : Noise 2) (t : ℕ) :=
  (atStep D (smallStep D) A w t).phase ≠ .correctedOnce

def firesNow (D : ℝ) (m : Memory) (v : Point) (i : Fin 2) :=
  threshold < D ∧ m.phase ≠ .correctedOnce ∧ trigger D m.z v (widths D (readRows m.files))
    (widths D (readRows (beforeSmall m v))) i

theorem flag_test :
    firesNow D (atStep D (smallStep D) A w t) (pos D (smallStep D) A w (t+1)) i ↔
    flag D A w t ∧ (onlineTape D (smallStep D) A w).event (t+1) i := by
  unfold firesNow flag
  rw [←(small_short D).files,stored_z (small_short D).1]
  exact ⟨fun hh => ⟨hh.2.1,hh.1,hh.2.2⟩,fun hh => ⟨hh.2.1,hh.1,hh.2.2⟩⟩

theorem phase_next :
    flag D A w (t+1) ↔ flag D A w t ∧ ∀ i, ¬(onlineTape D (smallStep D) A w).event (t+1) i := by
  unfold flag
  rw [next]
  let m := atStep D (smallStep D) A w t
  let v := pos D (smallStep D) A w (t+1)
  simp only [smallStep]
  split
  next he =>
    obtain ⟨i,hi⟩ := he
    exact iff_of_false (not_not.mpr rfl) (fun hh => hh.2 i (flag_test.mp hi).2)
  next he =>
    exact ⟨fun hh => ⟨hh,fun i hi => he ⟨i,flag_test.mpr ⟨hh,hi⟩⟩⟩,fun hh => hh.1⟩

theorem flag_iff :
    flag D A w t ↔ quiet (onlineTape D (smallStep D) A w) (t+1) := by
  induction t with
  | zero =>
    rw [quiet_next]
    exact iff_of_true (by simp [flag,initial_step,fresh]) ⟨quiet_zero _,
      fun _ he => (Nat.lt_irrefl 0) (event_pos he rfl)⟩
  | succ t ih => rw [phase_next,ih,←quiet_next]

theorem stored_change (hD : 0 < D) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    let g := smallStep D
    (atStep D g A w t).u = coefficients (saved D g A w t) (pos D g A w t)-
      change (onlineTape D g A w) t := by
  dsimp only
  cases t with
  | zero =>
    have hn : quiet (onlineTape D (smallStep D) A w) 1 :=
      flag_iff.mp (by simp [flag,initial_step,fresh])
    rw [change_quiet hn,sub_zero,initial,prior_coefficients hD.le];rfl
  | succ t =>
    let g := smallStep D
    let m := atStep D g A w t
    let v := pos D g A w (t+1)
    have hp := pop_of_fits ((small_short D).retains ha hw (t+1))
    funext i
    have he : (atStep D g A w (t+1)).u i =
        onRows (saved D g A w (t+1)) coefficients v i -
        if firesNow D m v i then shift D m.z v i else 0 := by
      rw [saved,(small_short D).files,next]
      dsimp only [g,v,m,smallStep,firesNow]
      congr 1
      split
      next h => exact (ite_eq_left h).symm
      next h => exact (ite_eq_right h).symm
    rw [he,onRows,ite_eq_left hp,Pi.sub_apply]
    dsimp only [m,v,g]
    simp only [flag_test,flag_iff,stored_z (small_short D).1,change]
    rfl

