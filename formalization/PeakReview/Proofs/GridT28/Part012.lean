module

public import PeakReview.Proofs.GridT28.Part011

/-! Terminal root 28, tasks covering leaves 17385 through 18954 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlrrrrlll : start.l.l.r.l.r.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llrlrrrrllr : start.l.l.r.l.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrrrrll : start.l.l.r.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.r.r.l.l pass_llrlrrrrlll pass_llrlrrrrllr

theorem pass_llrlrrrrlr : start.l.l.r.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrlrrrrl : start.l.l.r.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.r.l.r.r.r.r.l pass_llrlrrrrll pass_llrlrrrrlr

theorem pass_llrlrrrrr : start.l.l.r.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llrlrrrr : start.l.l.r.l.r.r.r.r.run = true :=
  Job.join start.l.l.r.l.r.r.r.r pass_llrlrrrrl pass_llrlrrrrr

theorem pass_llrlrrr : start.l.l.r.l.r.r.r.run = true :=
  Job.join start.l.l.r.l.r.r.r pass_llrlrrrl pass_llrlrrrr

theorem pass_llrlrr : start.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.r.l.r.r pass_llrlrrl pass_llrlrrr

theorem pass_llrlr : start.l.l.r.l.r.run = true :=
  Job.join start.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : start.l.l.r.l.run = true :=
  Job.join start.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrrllll : start.l.l.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrrlllrlll : start.l.l.r.r.l.l.l.r.l.l.l.run = true := by decide +kernel
