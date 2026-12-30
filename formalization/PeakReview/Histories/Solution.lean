module

public import PeakReview.Proofs.Path

/-! Dated feedback and unrestricted list policies. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Controllers may use the entire history and the time, including off-path inputs. -/
theorem Target.feedback :
  ∀ n : ℕ, (∀ U : Dated n, dated (undated U) = U) ∧
    ∀ K : Policy n,
    (∀ h : List (Vec n), h ≠ [] → undated (dated K) h = K h) ∧
    ∀ (A : Plant n) (w : Noise n) (x : Vec n) (t : ℕ),
      path (undated (dated K)) A w x t = path K A w x t := by
  exact Proof.feedback
