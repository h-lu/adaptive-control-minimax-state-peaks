module

public import PeakReview.Proofs.GridT24.Part038

/-! Terminal root 24, tasks covering leaves 57427 through 58843 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrrrllllr : start.l.l.r.r.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrllll : start.l.l.r.r.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.l.l.l pass_llrrrrlllll pass_llrrrrllllr

theorem pass_llrrrrlllr : start.l.l.r.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrlll : start.l.l.r.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.l.l pass_llrrrrllll pass_llrrrrlllr

theorem pass_llrrrrllr : start.l.l.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrll : start.l.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.l pass_llrrrrlll pass_llrrrrllr

theorem pass_llrrrrlr : start.l.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrrl : start.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.r.l pass_llrrrrll pass_llrrrrlr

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
