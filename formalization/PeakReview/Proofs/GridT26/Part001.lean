module

public import PeakReview.Proofs.GridT26.Part000

/-! Terminal root 26, tasks covering leaves 1520 through 2954 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T26Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlrr : start.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrlr : start.l.l.r.l.r.run = true :=
  Job.join start.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : start.l.l.r.l.run = true :=
  Job.join start.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrrll : start.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_llrrlr : start.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrl : start.l.l.r.r.l.run = true :=
  Job.join start.l.l.r.r.l pass_llrrll pass_llrrlr

theorem pass_llrrrll : start.l.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llrrrlr : start.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrl : start.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.l pass_llrrrll pass_llrrrlr

theorem pass_llrrrrl : start.l.l.r.r.r.r.l.run = true := by decide +kernel
