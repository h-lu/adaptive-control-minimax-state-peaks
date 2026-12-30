module

public import PeakReview.Proofs.GridT25.Part002

/-! Terminal root 25, tasks covering leaves 4149 through 5652 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T25Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrllr : start.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lrll : start.l.r.l.l.run = true :=
  Job.join start.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr

theorem pass_lrr : start.l.r.r.run = true := by decide +kernel

theorem pass_lr : start.l.r.run = true :=
  Job.join start.l.r pass_lrl pass_lrr

theorem pass_l : start.l.run = true :=
  Job.join start.l pass_ll pass_lr

theorem pass_rlll : start.r.l.l.l.run = true := by decide +kernel

theorem pass_rllr : start.r.l.l.r.run = true := by decide +kernel

theorem pass_rll : start.r.l.l.run = true :=
  Job.join start.r.l.l pass_rlll pass_rllr

theorem pass_rlr : start.r.l.r.run = true := by decide +kernel

theorem pass_rl : start.r.l.run = true :=
  Job.join start.r.l pass_rll pass_rlr

theorem pass_rr : start.r.r.run = true := by decide +kernel

theorem pass_r : start.r.run = true :=
  Job.join start.r pass_rl pass_rr

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 25) 144 (StatePeaks.termRoot 25) = true := by
  rw [← term_verify]
  exact pass_root
