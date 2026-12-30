module

public import PeakReview.Proofs.GridT04.Part000

/-! Terminal root 4, tasks covering leaves 1522 through 2983 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T04Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrl : start.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llrrrl : start.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llrrrr : start.l.l.r.r.r.r.run = true := by decide +kernel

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
