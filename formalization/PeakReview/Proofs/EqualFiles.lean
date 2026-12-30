module

public import PeakReview.Proofs.FireFlag

/-! The observation used for the row update is independent of the current command. -/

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

theorem residual (K : Policy 2) (A : Plant 2) (w : Noise 2) (t : ℕ) :
    state K A w 0 (t+1)-command K A w t = A *ᵥ state K A w 0 t+w t := by
  rw [state_succ,command];abel

theorem full_rows {L : Policy 2}
    (h : ∀ k ≤ t, state K A w 0 k = state L A w 0 k) :
    info D K A w (t+1) = info D L A w (t+1) := by
  induction t with
  | zero => rw [info_succ,info_succ,info_zero,info_zero,residual,residual,h 0 le_rfl]
  | succ t ih =>
    rw [info_succ D K,info_succ D L,residual,residual,h (t+1) le_rfl,ih (fun k hk => h k (hk.trans (Nat.le_succ t)))]

def narrow (f : Files) (z y : Point) : Files := fun i =>
  let S := readFile (f i)
  ⟨fun j => sInf (evals S (axis j)),fun j => sSup (evals S (axis j)),seen z (y i),(f i).first,blank⟩

theorem small_files {g : Step} (hg : short g) (D : ℝ) (A : Plant 2) (w : Noise 2) (t : ℕ) :
    (atStep D g A w (t+1)).files =
      narrow (atStep D g A w t).files (pos D g A w t) (A *ᵥ pos D g A w t + w t) := by
  rw [hg.files]
  have he : pos D g A w (t+1)-(atStep D g A w t).u = A *ᵥ pos D g A w t+w t := residual _ _ _ _
  funext i
  simp only [beforeSmall,stored_z hg.1,narrow,←Pi.sub_apply,he]

theorem small_equal {g g' : Step} (hg : short g) (hg' : short g')
    (h : ∀ k ≤ t, pos D g A w k = pos D g' A w k) :
    (atStep D g A w (t+1)).files = (atStep D g' A w (t+1)).files := by
  induction t with
  | zero => rw [small_files hg,small_files hg',initial_step,initial_step,h 0 le_rfl]
  | succ t ih =>
    rw [small_files hg,small_files hg',h (t+1) le_rfl,ih (fun k hk => h k (hk.trans (Nat.le_succ t)))]

theorem rows (D : ℝ) (A : Plant 2) (w : Noise 2) (b : Bool) (t : ℕ) :
    let r := makeTape D A w b false
    let u := makeTape D A w b true
    (∀ k ≤ t, r.x k = u.x k) → r.F (t+1) = u.F (t+1) := by
  cases b <;> intro r u h
  · exact full_rows (K := coefficient 2 D) (L := corrected D) (D := D) (A := A) (w := w) (t := t) h
  exact congrArg readRows (small_equal (D := D) (A := A) (w := w) (t := t)
    plain_short (small_short D) h)

