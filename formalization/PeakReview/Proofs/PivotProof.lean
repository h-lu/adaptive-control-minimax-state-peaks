module

public import PeakReview.Proofs.PivotCheck
import all Mathlib.Data.List.Sort

/-! Kernel verification over all clipped roots and 64 signed corners, with both children at every split. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

namespace Pack

variable {B : ℕ} {w : Expn n} {l : List (TermZ n)} {k : ℕ}

namespace Quartic

variable {c : PivotCase} {ep : EndCase} {s : Simplex 4} {j : Fin 64}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
theorem passed (c : PivotCase) : row c = true := by
  cases c <;> decide +kernel

theorem pivotTrees : Claim.pivotTrees := of_rows passed

