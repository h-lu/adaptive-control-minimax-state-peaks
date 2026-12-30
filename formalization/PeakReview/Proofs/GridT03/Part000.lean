module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 3, tasks covering leaves 1 through 492 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T03Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 3,144,termRoot 3⟩

theorem pass_l : start.l.run = true := by decide +kernel

theorem pass_r : start.r.run = true := by decide +kernel

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 3) 144 (StatePeaks.termRoot 3) = true := by
  rw [← term_verify]
  exact pass_root
