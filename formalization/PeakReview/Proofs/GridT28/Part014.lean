module

public import PeakReview.Proofs.GridT28.Part013

/-! Terminal root 28, tasks covering leaves 20311 through 21669 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrllrrll : start.l.l.r.r.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_llrrllrrlr : start.l.l.r.r.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrllrrl : start.l.l.r.r.l.l.r.r.l.run = true :=
  Job.join start.l.l.r.r.l.l.r.r.l pass_llrrllrrll pass_llrrllrrlr

theorem pass_llrrllrrr : start.l.l.r.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llrrllrr : start.l.l.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.r.r.l.l.r.r pass_llrrllrrl pass_llrrllrrr

theorem pass_llrrllr : start.l.l.r.r.l.l.r.run = true :=
  Job.join start.l.l.r.r.l.l.r pass_llrrllrl pass_llrrllrr

theorem pass_llrrll : start.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.l.l pass_llrrlll pass_llrrllr

theorem pass_llrrlrll : start.l.l.r.r.l.r.l.l.run = true := by decide +kernel

theorem pass_llrrlrlrllll : start.l.l.r.r.l.r.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrrlrlrlllr : start.l.l.r.r.l.r.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrlrlrlll : start.l.l.r.r.l.r.l.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.l.r.l.r.l.l.l pass_llrrlrlrllll pass_llrrlrlrlllr
