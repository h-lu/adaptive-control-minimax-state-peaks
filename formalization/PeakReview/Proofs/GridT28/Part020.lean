module

public import PeakReview.Proofs.GridT28.Part019

/-! Terminal root 28, tasks covering leaves 29142 through 30686 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrrrrllllr : start.l.l.r.r.r.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrrllll : start.l.l.r.r.r.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.r.l.l.l.l pass_llrrrrrlllll pass_llrrrrrllllr

theorem pass_llrrrrrlllrl : start.l.l.r.r.r.r.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llrrrrrlllrr : start.l.l.r.r.r.r.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llrrrrrlllr : start.l.l.r.r.r.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.r.r.r.r.r.l.l.l.r pass_llrrrrrlllrl pass_llrrrrrlllrr

theorem pass_llrrrrrlll : start.l.l.r.r.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.r.l.l.l pass_llrrrrrllll pass_llrrrrrlllr

theorem pass_llrrrrrllr : start.l.l.r.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrrll : start.l.l.r.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.r.l.l pass_llrrrrrlll pass_llrrrrrllr

theorem pass_llrrrrrlr : start.l.l.r.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrrrl : start.l.l.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.r.r.l pass_llrrrrrll pass_llrrrrrlr

theorem pass_llrrrrrrlll : start.l.l.r.r.r.r.r.r.l.l.l.run = true := by decide +kernel
