module

public import PeakReview.Proofs.GridT26.Part001

/-! Terminal root 26, tasks covering leaves 2955 through 4526 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T26Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrrrr : start.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llrrrr : start.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.r.r.r.r pass_llrrrrl pass_llrrrrr

theorem pass_llrrr : start.l.l.r.r.r.run = true :=
  Job.join start.l.l.r.r.r pass_llrrrl pass_llrrrr

theorem pass_llrr : start.l.l.r.r.run = true :=
  Job.join start.l.l.r.r pass_llrrl pass_llrrr

theorem pass_llr : start.l.l.r.run = true :=
  Job.join start.l.l.r pass_llrl pass_llrr

theorem pass_ll : start.l.l.run = true :=
  Job.join start.l.l pass_lll pass_llr

theorem pass_lrlll : start.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lrllrl : start.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lrllrr : start.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lrllr : start.l.r.l.l.r.run = true :=
  Job.join start.l.r.l.l.r pass_lrllrl pass_lrllrr

theorem pass_lrll : start.l.r.l.l.run = true :=
  Job.join start.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr

theorem pass_lrrlll : start.l.r.r.l.l.l.run = true := by decide +kernel
