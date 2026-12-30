module

public import PeakReview.Proofs.GridT01.Part000

/-! Terminal root 1, tasks covering leaves 1502 through 2058 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T01Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rll : start.r.l.l.run = true := by decide +kernel

theorem pass_rlr : start.r.l.r.run = true := by decide +kernel

theorem pass_rl : start.r.l.run = true :=
  Job.join start.r.l pass_rll pass_rlr

theorem pass_rr : start.r.r.run = true := by decide +kernel

theorem pass_r : start.r.run = true :=
  Job.join start.r pass_rl pass_rr

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 1) 144 (StatePeaks.termRoot 1) = true := by
  rw [← term_verify]
  exact pass_root
