module

public import PeakReview.Proofs.GridT15.Part024

/-! Terminal root 15, tasks covering leaves 36816 through 37748 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrr : start.l.r.r.run = true := by decide +kernel

theorem pass_lr : start.l.r.run = true :=
  Job.join start.l.r pass_lrl pass_lrr

theorem pass_l : start.l.run = true :=
  Job.join start.l pass_ll pass_lr

theorem pass_rllll : start.r.l.l.l.l.run = true := by decide +kernel

theorem pass_rlllrl : start.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_rlllrr : start.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_rlllr : start.r.l.l.l.r.run = true :=
  Job.join start.r.l.l.l.r pass_rlllrl pass_rlllrr

theorem pass_rlll : start.r.l.l.l.run = true :=
  Job.join start.r.l.l.l pass_rllll pass_rlllr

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

theorem checked : verifyTree (StatePeaks.termNode 15) 144 (StatePeaks.termRoot 15) = true := by
  rw [← term_verify]
  exact pass_root
