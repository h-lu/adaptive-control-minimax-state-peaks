module

public import PeakReview.Proofs.PreSwitch

/-! Both row selection options fit the translated slice on the actual trajectory. -/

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

theorem cancellation (hn : (r.atTime t).phase ≠ .centering) (i) :
    r.D*((r.atTime t).G i ⬝ᵥ r.x t) = -(r.atTime t).u i := by
  by_cases hd : (r.atTime t).phase = .delayed
  · cases t with
    | zero => rw [zero] at hd;contradiction
    | succ t =>
      rw [advance,was_delayed hd]
      simp only [output,Gain.cancel,Pi.smul_apply,smul_eq_mul]
      ring
  obtain ⟨hu,hg⟩ := wait_eq (was_waiting hn hd)
  simp [hu,hg]

theorem after_delay (hr : r.valid) (hn : (r.atTime t).phase ≠ .centering)
    (hp : p ∈ recent r t i) : p-r.D • (r.atTime t).G i ∈ box 2 r.D := by
  have hb := recent_box hn i hp
  by_cases hd : (r.atTime t).phase = .delayed
  · cases t with
    | zero => rw [zero] at hd;contradiction
    | succ t =>
      have he := was_delayed hd
      have hs := pre_strip (.inr he) (recently hp).1
      have hm : normRow r.D p ∈ single (r.D • r.x t) (r.x (t+1)) i :=
        ⟨normalize (pos hr) hb,by rw [eval_norm (pos hr)];exact hs⟩
      rw [translated_box (pos hr),advance,he]
      exact Gain.translated_row hm
  rw [(wait_eq (was_waiting hn hd)).2,Pi.zero_apply,smul_zero,sub_zero]
  exact hb

theorem selected_eq (hr : r.valid) (hn : (r.atTime t).phase ≠ .centering) (force : Bool) :
    selected r t force = switchedRows r.D (recent r t) (r.atTime t) (r.x (t+1)) force := by
  unfold selected
  split
  next hb =>
    have hc : ∀ i, r.D*((mem r t).G i ⬝ᵥ (mem r t).z) = -(mem r t).u i := by
      intro i
      rw [mem_z hb]
      have hh := cancellation hn i
      rw [of_stored hb] at hh
      exact hh
    rw [stored_selection (pos hr) hc,of_stored hb,recent,ite_eq_left hb]
  rfl

def slice (r : Run) (t : ℕ) (i : Fin 2) :=
  inflate r.D ((r.atTime t).G i) (single (r.D • r.x t) (r.x (t+1)) i)
def useSlice (r : Run) (t : ℕ) (force : Bool) (i : Fin 2) :=
  force = true ∨ rad (evals (single (r.D • r.x t) (r.x (t+1)) i) (r.x (t+1))) ≤ 2+2*r.D

theorem selected_choice (hr : r.valid) (hn : (r.atTime t).phase ≠ .centering) (force : Bool) (i) :
    selected r t force i = if useSlice r t force i then slice r t i else recent r t i := by
  rw [selected_eq hr hn]
  unfold switchedRows
  rw [at_z]
  split
  next h => exact (ite_eq_left (show useSlice r t force i from h)).symm
  next h => exact (ite_eq_right (show ¬useSlice r t force i from h)).symm

theorem slice_iff (hr : r.valid) (hn : (r.atTime t).phase ≠ .centering) :
    p ∈ slice r t i ↔ p-r.D • (r.atTime t).G i ∈ box 2 r.D ∧ strip r t i p :=
  mem_inflate (pos hr) (cancellation hn i)

theorem within (hr : r.valid) (hn : (r.atTime t).phase ≠ .centering) (force : Bool) (i) :
    recent r t i ⊆ selected r t force i ∧ selected r t force i ⊆ slice r t i := by
  have ha : recent r t i ⊆ slice r t i :=
    fun _ hp => (slice_iff hr hn).mpr ⟨after_delay hr hn hp,(recently hp).2⟩
  rw [selected_choice hr hn]
  split
  · exact ⟨ha,Set.Subset.rfl⟩
  exact ⟨Set.Subset.rfl,ha⟩

