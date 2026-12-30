module

public import PeakReview.Proofs.GridT28.Part012

/-! Terminal root 28, tasks covering leaves 18955 through 20310 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrlllrllr : start.l.l.r.r.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrlllrll : start.l.l.r.r.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.r.r.l.l.l.r.l.l pass_llrrlllrlll pass_llrrlllrllr

theorem pass_llrrlllrlrl : start.l.l.r.r.l.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llrrlllrlrr : start.l.l.r.r.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrlllrlr : start.l.l.r.r.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.l.l.r.l.r pass_llrrlllrlrl pass_llrrlllrlrr

theorem pass_llrrlllrl : start.l.l.r.r.l.l.l.r.l.run = true :=
  Job.join start.l.l.r.r.l.l.l.r.l pass_llrrlllrll pass_llrrlllrlr

theorem pass_llrrlllrr : start.l.l.r.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llrrlllr : start.l.l.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.r.r.l.l.l.r pass_llrrlllrl pass_llrrlllrr

theorem pass_llrrlll : start.l.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.l.l.l pass_llrrllll pass_llrrlllr

theorem pass_llrrllrl : start.l.l.r.r.l.l.r.l.run = true := by decide +kernel
