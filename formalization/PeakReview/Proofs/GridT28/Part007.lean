module

public import PeakReview.Proofs.GridT28.Part006

/-! Terminal root 28, tasks covering leaves 10104 through 11651 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrrrlr : start.l.l.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrrrl : start.l.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l pass_lllrrrrll pass_lllrrrrlr

theorem pass_lllrrrrrlll : start.l.l.l.r.r.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lllrrrrrllrl : start.l.l.l.r.r.r.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrrrrrllrr : start.l.l.l.r.r.r.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrrrrrllr : start.l.l.l.r.r.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.r.r.r.r.r.l.l.r pass_lllrrrrrllrl pass_lllrrrrrllrr

theorem pass_lllrrrrrll : start.l.l.l.r.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.r.l.l pass_lllrrrrrlll pass_lllrrrrrllr

theorem pass_lllrrrrrlr : start.l.l.l.r.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrrrrl : start.l.l.l.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.r.l pass_lllrrrrrll pass_lllrrrrrlr

theorem pass_lllrrrrrr : start.l.l.l.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllrrrrr : start.l.l.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.r.r.r.r.r pass_lllrrrrrl pass_lllrrrrrr

theorem pass_lllrrrr : start.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.r.r.r.r pass_lllrrrrl pass_lllrrrrr

theorem pass_lllrrr : start.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.r.r.r pass_lllrrrl pass_lllrrrr

theorem pass_lllrr : start.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.r pass_lllrrl pass_lllrrr

theorem pass_lllr : start.l.l.l.r.run = true :=
  Job.join start.l.l.l.r pass_lllrl pass_lllrr

theorem pass_lll : start.l.l.l.run = true :=
  Job.join start.l.l.l pass_llll pass_lllr

theorem pass_llrllll : start.l.l.r.l.l.l.l.run = true := by decide +kernel
