module

public import PeakReview.Proofs.GridT28.Part015

/-! Terminal root 28, tasks covering leaves 23135 through 24566 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrlrrrlll : start.l.l.r.r.l.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llrrlrrrllr : start.l.l.r.r.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrlrrrll : start.l.l.r.r.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.l.r.r.r.l.l pass_llrrlrrrlll pass_llrrlrrrllr

theorem pass_llrrlrrrlrl : start.l.l.r.r.l.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_llrrlrrrlrr : start.l.l.r.r.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrlrrrlr : start.l.l.r.r.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.r.r.r.l.r pass_llrrlrrrlrl pass_llrrlrrrlrr

theorem pass_llrrlrrrl : start.l.l.r.r.l.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.l.r.r.r.l pass_llrrlrrrll pass_llrrlrrrlr

theorem pass_llrrlrrrr : start.l.l.r.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llrrlrrr : start.l.l.r.r.l.r.r.r.run = true :=
  Job.join start.l.l.r.r.l.r.r.r pass_llrrlrrrl pass_llrrlrrrr

theorem pass_llrrlrr : start.l.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.r.r.l.r.r pass_llrrlrrl pass_llrrlrrr

theorem pass_llrrlr : start.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.r pass_llrrlrl pass_llrrlrr

theorem pass_llrrl : start.l.l.r.r.l.run = true :=
  Job.join start.l.l.r.r.l pass_llrrll pass_llrrlr

theorem pass_llrrrllll : start.l.l.r.r.r.l.l.l.l.run = true := by decide +kernel
