module

public import PeakReview.Proofs.GridT06.Part001

/-! Terminal root 6, tasks covering leaves 3012 through 3509 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T06Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rrlr : start.r.r.l.r.run = true := by decide +kernel

theorem pass_rrl : start.r.r.l.run = true :=
  Job.join start.r.r.l pass_rrll pass_rrlr

theorem pass_rrr : start.r.r.r.run = true := by decide +kernel

theorem pass_rr : start.r.r.run = true :=
  Job.join start.r.r pass_rrl pass_rrr

theorem pass_r : start.r.run = true :=
  Job.join start.r pass_rl pass_rr

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 6) 144 (StatePeaks.termRoot 6) = true := by
  rw [← term_verify]
  exact pass_root
