module

public import PeakReview.Proofs.RecordFile
public import PeakReview.Proofs.PassivePeak

/-! Retention and hull estimates for the bounded prediction recorder from rest. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Store

variable {A : Plant 2} {w : Noise 2} {m : Memory} {f : Files} {B : Rows 2}
  {k l t : ℕ} {step : Step} {v : Point}

theorem record_z (m : Memory) (v : Point) : (recordStep m v).z = v := rfl

theorem record_retained (D : ℝ) : retained D recordStep := by
  intro A w ha hw t
  change fits (saved D recordStep A w t) A
  induction t with
  | zero => rw [initial];exact ha
  | succ t ih =>
    rw [saved,next]
    exact record_fits ih (next_strip record_z hw D A t)

theorem true_file (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    fits (saved D recordStep A w t) A := record_retained D _ _ ha hw t

theorem record_prior (D : ℝ) (A : Plant 2) (w : Noise 2) (t : ℕ) (i) :
    saved D recordStep A w t i ⊆ box 2 D := by
  have he : ((atStep D recordStep A w t).files i).lo = (fun _ => -D) ∧
      ((atStep D recordStep A w t).files i).hi = (fun _ => D) := by
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih => rw [next];exact ih
  intro p hp j
  have hb := hp.1 j
  rw [he.1,he.2] at hb
  exact abs_le.mpr hb

theorem record_command (hD : 0 ≤ D) (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    (atStep D recordStep A w t).u = predict (saved D recordStep A w t) (pos D recordStep A w t) := by
  have hp := pop_of_fits (true_file ha hw t)
  cases t with
  | zero => rw [initial,prior_predict hD];rfl
  | succ t =>
    rw [saved] at hp ⊢
    rw [next] at hp ⊢
    exact ite_eq_left hp

theorem record_archive (hD : 0 ≤ D) (ha : fits (prior 2 D) A) (hw : legal w) (hl : l ≤ k+3) :
    Archive (saved D recordStep A w) (pos D recordStep A w)
      (fun j => (atStep D recordStep A w j).u) A k l := by
  refine ⟨fun j _ => true_file ha hw j,fun _ _ _ => ⟨file_compact _,file_convex _⟩,
    fun j _ => record_command hD ha hw j,?_⟩
  rintro j ⟨hj,hj'⟩ t ⟨ht,ht'⟩ i p hp
  have he := record_next (M := atStep D recordStep A w) (X := pos D recordStep A w) (k := j) (t := t)
    (i := i) (fun _ _ => next ..) ht (by omega) (pop_of_fits (true_file ha hw j)) hp
  rw [stored_z record_z] at he
  exact he

theorem record_block (hD : 0 ≤ D) (ha : fits (prior 2 D) A) (hw : legal w) (j : ℕ) :
    let U := fun l => hull (saved D recordStep A w) (j+l) (j+2)
    let X := fun l => pos D recordStep A w (j+l)
    centerBlock U X A ∧ spanBound D (U 0) := by
  have h := record_archive hD ha hw (k := j) (l := j+2) (by omega)
  have hj : j ∈ Set.Icc j (j+2) := ⟨le_rfl,by omega⟩
  refine ⟨h.block le_rfl le_rfl ?_,span_of_good ?_⟩
  · intro k
    rw [play,add_sub_cancel_left]
    exact hw _
  intro i
  refine ⟨⟨_,h.true_row hj i⟩,(h.shapes hj i).1,(h.shapes hj i).2,?_⟩
  exact hull_sub (F := saved D recordStep A w) (prior_good 2 hD i).2.2.1
    (fun t _ => record_prior _ _ _ t i)

