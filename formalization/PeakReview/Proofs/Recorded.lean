module

public import PeakReview.Proofs.Recorder
public import PeakReview.Proofs.CoeffTrace

/-! Exact agreement for the first four states, and the peak of functional centering with three strips. -/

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

theorem padding (D : ℝ) (A : Plant 2) (w : Noise 2) (ht : t ≤ 2) (i) :
    ((atStep D recordStep A w t).files i).third = blank := by
  interval_cases t
  · rfl
  · rw [next];rfl
  rw [next,next];rfl

theorem record_prefix (ha : fits (prior 2 D) A) (hw : legal w) (ht : t ≤ 3) :
    saved D recordStep A w t = info D (online D recordStep) A w t := by
  induction t with
  | zero => rw [initial,info_zero]
  | succ t ih =>
    rw [info_succ,←ih (by omega)]
    have h := record_exact (padding D A w (t := t) (by omega))
      (pop_of_fits (true_file ha hw t)) (pos D recordStep A w (t+1))
    rw [stored_z record_z] at h
    rw [saved,next]
    exact h


theorem recorded_prefix (hD : 0 ≤ D) (ha : fits (prior 2 D) A) (hw : legal w) (ht : t ≤ 3) :
    let K := online D recordStep
    let J := functional 2 D
    path K A w 0 t = path J A w 0 t ∧
    saved D recordStep A w t = info D J A w t ∧
    command K A w t = command J A w t := by
  let K := online D recordStep
  let J := functional 2 D
  have action (j) (hf : saved D recordStep A w j = info D J A w j)
      (hx : path K A w 0 j = path J A w 0 j) :
      command K A w j = command J A w j := by
    have he := record_command hD ha hw j
    have hy : pos D recordStep A w j = state J A w 0 j := congrArg lastState hx
    rw [hf,hy] at he
    exact he.trans (functional_eq (pop_of_fits (fits_path J 0 ha hw j))).symm
  induction t with
  | zero =>
    have he : saved D recordStep A w 0 = info D J A w 0 := by rw [initial,info_zero]
    exact ⟨rfl,he,action 0 he rfl⟩
  | succ t ih =>
    obtain ⟨hp,hf,hk⟩ := ih (by omega)
    have hx : path K A w 0 (t+1) = path J A w 0 (t+1) := by
      change K (path K A w 0 t) = J (path J A w 0 t) at hk
      rw [path,path,hk,hp]
    have hy : pos D recordStep A w (t+1) = state J A w 0 (t+1) := congrArg lastState hx
    have hz : pos D recordStep A w t = state J A w 0 t := congrArg lastState hp
    have he : saved D recordStep A w (t+1) = info D J A w (t+1) := by
      have hh := record_exact (padding D A w (t := t) (by omega))
        (pop_of_fits (true_file ha hw t)) (pos D recordStep A w (t+1))
      rw [stored_z record_z] at hh
      change _ = update (saved D recordStep A w t) _ (pos D recordStep A w (t+1)-command K A w t) at hh
      rw [hf,hz,hy,hk] at hh
      rw [info_succ,saved,next,hy]
      exact hh
    exact ⟨hx,he,action _ he hx⟩

theorem recorded : Claim.recorded := by
  intro D hD A w ha hw
  refine ⟨?_,record_block hD ha hw⟩
  intro t ht
  obtain ⟨hp,_,hk⟩ := recorded_prefix hD ha hw ht
  exact ⟨record_prefix ha hw ht,congrArg lastState hp,hk⟩

