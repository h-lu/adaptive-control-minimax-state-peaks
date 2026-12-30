module

public import PeakReview.Proofs.SelectedFiles

/-! Retention, compactness and convexity of the actual row sets in all four runs. -/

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

theorem recent_fits (hr : r.valid) (hf : fits (r.atTime t).F r.A) : fits (recent r t) r.A := by
  intro i
  unfold recent
  split
  next hb =>
    rw [mem_rows hb] at hf
    refine ⟨fun j => abs_le.mp (hr.2.1 i j),?_,(hf i).2.1,blank_ok _⟩
    simp only [lastTwo]
    rw [seen_iff,mem_z hb,mem_u hb]
    exact true_strip hr t i
  rw [full,at_z]
  exact ⟨hf i,true_strip hr t i⟩

theorem kept_fits (hr : r.valid) (hf : fits (r.atTime t).F r.A) : fits (kept r t) r.A := by
  unfold kept
  split
  next hb =>
    rw [mem_rows hb] at hf
    apply record_fits hf
    intro i
    rw [seen_iff,mem_z hb,mem_u hb]
    exact true_strip hr t i
  rw [full,at_z]
  exact fun i => ⟨hf i,true_strip hr t i⟩

theorem retained (hr : r.valid) (t : ℕ) : fits (r.atTime t).F r.A := by
  induction t with
  | zero => rw [zero];exact hr.2.1
  | succ t ih =>
    rw [advance]
    cases he : mode r t with
    | reset => exact hr.2.1
    | follow => exact kept_fits hr ih
    | wait | delay => exact recent_fits hr ih
    | pick force => exact fun i => (within hr (pick_prior he) force i).1 (recent_fits hr ih i)

def shape (S : Set Point) := IsCompact S ∧ Convex ℝ S

theorem shape_update (h : shape (F i)) (z v : Point) : shape (update F z v i) :=
  ⟨h.1.inter_right (strip_closed z (v i) 1),h.2.inter (strip_convex z (v i) 1)⟩

theorem shape_box (hD : 0 ≤ D) : shape (box 2 D) :=
  ⟨(prior_good 2 hD 0).2.1,(prior_good 2 hD 0).2.2.1⟩

theorem shape_file (f : File) : shape (readFile f) := ⟨file_compact f,file_convex f⟩

theorem shape_slice (hr : r.valid) (hn : (r.atTime t).phase ≠ .centering) (i) :
    shape (slice r t i) := by
  let c := (r.atTime t).G i
  let C := Set.Icc (fun j => r.D*(c j-1)) (fun j => r.D*(c j+1))
  have he : slice r t i = C ∩ {p | strip r t i p} := by
    ext p
    rw [slice_iff hr hn,←file_box]
    simp only [C,Set.mem_inter_iff,Set.mem_Icc,Pi.le_def,c,Set.mem_ofPred_eq,forall_and]
  rw [he]
  exact ⟨isCompact_Icc.inter_right (strip_closed _ _ _),(convex_Icc _ _).inter (strip_convex _ _ _)⟩

theorem shapes (hr : r.valid) (t : ℕ) (i) : shape ((r.atTime t).F i) := by
  induction t with
  | zero => rw [zero];exact shape_box (pos hr).le
  | succ t ih =>
    have hb : shape (recent r t i) := by
      unfold recent
      split
      · exact shape_file _
      exact shape_update ih _ _
    rw [advance]
    cases he : mode r t with
    | reset => exact shape_box (pos hr).le
    | follow =>
      change shape (kept r t i)
      unfold kept
      split
      · exact shape_file _
      exact shape_update ih _ _
    | wait | delay => exact hb
    | pick force =>
      change shape (selected r t force i)
      rw [selected_choice hr (pick_prior he)]
      split
      · exact shape_slice hr (pick_prior he) _
      exact hb

theorem action (hr : r.valid) (hc : (r.atTime t).phase = .centering) :
    (r.atTime t).u = predict (r.atTime t).F (r.x t) := by
  rw [(centered hc).1,onRows,ite_eq_left (pop_of_fits (retained hr t))]

