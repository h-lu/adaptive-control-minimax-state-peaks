module

public import PeakReview.Proofs.GridT25.Part000

/-! Terminal root 25, tasks covering leaves 1347 through 2808 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T25Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrllr : start.l.l.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llllrrll : start.l.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.l pass_llllrrlll pass_llllrrllr

theorem pass_llllrrlr : start.l.l.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrrl : start.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.l pass_llllrrll pass_llllrrlr

theorem pass_llllrrr : start.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrr : start.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r pass_llllrrl pass_llllrrr

theorem pass_llllr : start.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r pass_llllrl pass_llllrr

theorem pass_llll : start.l.l.l.l.run = true :=
  Job.join start.l.l.l.l pass_lllll pass_llllr

theorem pass_lllrl : start.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrrl : start.l.l.l.r.r.l.run = true := by decide +kernel
