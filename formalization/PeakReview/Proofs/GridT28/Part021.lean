module

public import PeakReview.Proofs.GridT28.Part020

/-! Terminal root 28, tasks covering leaves 30687 through 32254 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrrrrrllr : start.l.l.r.r.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrrrll : start.l.l.r.r.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.r.r.l.l pass_llrrrrrrlll pass_llrrrrrrllr

theorem pass_llrrrrrrlr : start.l.l.r.r.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrrrrl : start.l.l.r.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.r.r.r.l pass_llrrrrrrll pass_llrrrrrrlr

theorem pass_llrrrrrrr : start.l.l.r.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llrrrrrr : start.l.l.r.r.r.r.r.r.run = true :=
  Job.join start.l.l.r.r.r.r.r.r pass_llrrrrrrl pass_llrrrrrrr

theorem pass_llrrrrr : start.l.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.r.r.r.r.r pass_llrrrrrl pass_llrrrrrr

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

theorem pass_lrllll : start.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lrlllr : start.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lrlll : start.l.r.l.l.l.run = true :=
  Job.join start.l.r.l.l.l pass_lrllll pass_lrlllr

theorem pass_lrllrll : start.l.r.l.l.r.l.l.run = true := by decide +kernel
