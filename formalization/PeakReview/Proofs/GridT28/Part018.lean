module

public import PeakReview.Proofs.GridT28.Part017

/-! Terminal root 28, tasks covering leaves 26107 through 27693 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrrlrrll : start.l.l.r.r.r.l.r.r.l.l.run = true := by decide +kernel

theorem pass_llrrrlrrlr : start.l.l.r.r.r.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrlrrl : start.l.l.r.r.r.l.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.l.r.r.l pass_llrrrlrrll pass_llrrrlrrlr

theorem pass_llrrrlrrr : start.l.l.r.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llrrrlrr : start.l.l.r.r.r.l.r.r.run = true :=
  Job.join start.l.l.r.r.r.l.r.r pass_llrrrlrrl pass_llrrrlrrr

theorem pass_llrrrlr : start.l.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.r.r.r.l.r pass_llrrrlrl pass_llrrrlrr

theorem pass_llrrrl : start.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.l pass_llrrrll pass_llrrrlr

theorem pass_llrrrrlllll : start.l.l.r.r.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llrrrrllllr : start.l.l.r.r.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrllll : start.l.l.r.r.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.l.l.l pass_llrrrrlllll pass_llrrrrllllr

theorem pass_llrrrrlllr : start.l.l.r.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrlll : start.l.l.r.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.l.l pass_llrrrrllll pass_llrrrrlllr

theorem pass_llrrrrllr : start.l.l.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrll : start.l.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.l pass_llrrrrlll pass_llrrrrllr
