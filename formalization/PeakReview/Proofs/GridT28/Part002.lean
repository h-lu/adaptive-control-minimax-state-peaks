module

public import PeakReview.Proofs.GridT28.Part001

/-! Terminal root 28, tasks covering leaves 2888 through 4276 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrlr : start.l.l.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrrl : start.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.l pass_llllrrll pass_llllrrlr

theorem pass_llllrrrl : start.l.l.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrll : start.l.l.l.l.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llllrrrrlr : start.l.l.l.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrrrrl : start.l.l.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l pass_llllrrrrll pass_llllrrrrlr

theorem pass_llllrrrrr : start.l.l.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrr : start.l.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r pass_llllrrrrl pass_llllrrrrr

theorem pass_llllrrr : start.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r pass_llllrrrl pass_llllrrrr

theorem pass_llllrr : start.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r pass_llllrrl pass_llllrrr

theorem pass_llllr : start.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r pass_llllrl pass_llllrr

theorem pass_llll : start.l.l.l.l.run = true :=
  Job.join start.l.l.l.l pass_lllll pass_llllr

theorem pass_lllrllll : start.l.l.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrlllrll : start.l.l.l.r.l.l.l.r.l.l.run = true := by decide +kernel
