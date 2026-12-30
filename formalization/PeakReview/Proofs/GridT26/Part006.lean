module

public import PeakReview.Proofs.GridT26.Part005

/-! Terminal root 26, tasks covering leaves 8971 through 9241 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T26Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rrr : start.r.r.r.run = true := by decide +kernel

theorem pass_rr : start.r.r.run = true :=
  Job.join start.r.r pass_rrl pass_rrr

theorem pass_r : start.r.run = true :=
  Job.join start.r pass_rl pass_rr

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 26) 144 (StatePeaks.termRoot 26) = true := by
  rw [← term_verify]
  exact pass_root
