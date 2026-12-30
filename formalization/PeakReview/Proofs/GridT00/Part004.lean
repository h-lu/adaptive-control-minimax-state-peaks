module

public import PeakReview.Proofs.GridT00.Part003

/-! Terminal root 0, tasks covering leaves 5834 through 6687 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T00Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rrlrl : start.r.r.l.r.l.run = true := by decide +kernel

theorem pass_rrlrr : start.r.r.l.r.r.run = true := by decide +kernel

theorem pass_rrlr : start.r.r.l.r.run = true :=
  Job.join start.r.r.l.r pass_rrlrl pass_rrlrr

theorem pass_rrl : start.r.r.l.run = true :=
  Job.join start.r.r.l pass_rrll pass_rrlr

theorem pass_rrrl : start.r.r.r.l.run = true := by decide +kernel

theorem pass_rrrr : start.r.r.r.r.run = true := by decide +kernel

theorem pass_rrr : start.r.r.r.run = true :=
  Job.join start.r.r.r pass_rrrl pass_rrrr

theorem pass_rr : start.r.r.run = true :=
  Job.join start.r.r pass_rrl pass_rrr

theorem pass_r : start.r.run = true :=
  Job.join start.r pass_rl pass_rr

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 0) 144 (StatePeaks.termRoot 0) = true := by
  rw [← term_verify]
  exact pass_root
