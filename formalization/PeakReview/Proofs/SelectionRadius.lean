module

public import PeakReview.Proofs.SelectRows

/-! The initial prediction uses a small single interval or the two actual observations before the switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Blocks

open Store

variable {r : Run} {v z f p g : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool} {i j : Fin 2} {D : ℝ}

theorem forced (hr : r.valid) (hm : mode r t = .pick true) : ‖r.D • r.x t‖ ≤ r.D := by
  obtain ⟨hl,hn,hd,_⟩ := passes hm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos hr)]
  exact mul_le_of_le_one_right (pos hr).le (large_wait hl (was_waiting hn hd))

theorem unforced (hm : mode r t = .pick false) : before r t := by
  rcases (passes hm).2 with ⟨hl,_⟩|⟨hl,hd,_⟩
  · exact .inl ⟨hl,medium_wait hl (pick_prior hm)⟩
  exact .inr ⟨hl,hd⟩

theorem picked_run (hr : r.valid) (hl : r.large = true) (hm : mode r t = .pick force) :
    picked r.D (r.Z (t+1)) (r.x (t+1)) (normal r t) := by
  refine ⟨Rebase.large hr hl,normal_good hr hm,?_⟩
  cases force
  · have hd : (r.atTime t).phase = .delayed :=
      ((passes hm).2.resolve_left fun h => Bool.false_ne_true (h.1.symm.trans hl)).2.1
    refine .inr ⟨?_,selection hr hm⟩
    rw [Rebase.z_bound r _ hr,Nat.add_sub_cancel]
    exact le_mul_of_one_le_right (pos hr).le (delayed_size hd).le
  exact .inl ⟨forced hr hm,(passes hm).2.2.2.2,
    funext fun _ => normal_single hr hm (.inl rfl)⟩

theorem at_pick (hr : r.valid) (hl : r.large = true) (hs : r.switch t) :
    ∃ E c, picked r.D (r.Z t) (r.x t) E ∧ (r.atTime t).F = physical r.D c E := by
  cases t with
  | zero => exact (Nat.lt_irrefl _ hs.1).elim
  | succ t =>
    obtain ⟨_,hm⟩ := switch_pick hs
    exact ⟨_,_,picked_run hr hl hm,normal_eq hr t⟩

theorem slice_bound (hr : r.valid) (hm : mode r t = .pick force)
    (hu : useSlice r t force i) :
    rad (evals ((r.atTime (t+1)).F i) (r.x (t+1))) ≤ P r.D-1 := by
  have hs := Rebase.single_pop (normal_good hr hm) (normal_sub hr hm)
  have ht : rad (evals (single (r.D • r.x t) (r.x (t+1)) i) (r.x (t+1))) ≤ 2+2*r.D := by
    rcases hu with rfl|hh
    · exact Rebase.slice_small (pos hr) (forced hr hm) hs i
    exact hh
  have hg := Rebase.norm_single hs i
  let c := (r.atTime t).G i
  let v := r.x (t+1)
  have he := (affine_eval (x := v) (y := v) (e := fun f => r.D • (c+f))
    (a := r.D) (b := r.D*(c ⬝ᵥ v)) hg.1 hg.2.1 (fun p => by
      rw [smul_dotProduct,smul_eq_mul,add_dotProduct];ring)).2
  rw [abs_of_pos (pos hr)] at he
  rw [picked_eq hm,selected_choice hr (pick_prior hm),ite_eq_left hu]
  apply he.le.trans
  unfold P
  linarith only [mul_le_mul_of_nonneg_left ht (pos hr).le]

theorem switch_first (hr : r.valid) (hs : r.switch t) : ‖r.x (t+1)‖ ≤ P r.D := by
  apply next_size hr hs.2.2
  intro i
  cases t with
  | zero => exact (Nat.lt_irrefl _ hs.1).elim
  | succ t =>
    obtain ⟨force,hm⟩ := switch_pick hs
    by_cases hu : useSlice r t force i
    · exact slice_bound hr hm hu
    have he : force = false := by
      cases force
      · rfl
      exact (hu (.inl rfl)).elim
    subst force
    have hb := unforced hm
    apply before_radius (i := i) hr hb (shapes hr _ _).1 ⟨_,retained hr _ _⟩
    rw [picked_eq hm,selected_choice hr (pick_prior hm),ite_eq_right hu]
    exact fun _ hh => both_recent hb hh

