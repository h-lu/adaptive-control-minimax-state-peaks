module

public import PeakReview.Proofs.GridT15.Part010

/-! Terminal root 15, tasks covering leaves 15969 through 17431 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrll : start.l.l.l.l.l.l.r.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llllllrlrrrlr : start.l.l.l.l.l.l.r.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllllrlrrrl : start.l.l.l.l.l.l.r.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.r.r.l pass_llllllrlrrrll pass_llllllrlrrrlr

theorem pass_llllllrlrrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llllllrlrrr : start.l.l.l.l.l.l.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.r.r pass_llllllrlrrrl pass_llllllrlrrrr

theorem pass_llllllrlrr : start.l.l.l.l.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.r pass_llllllrlrrl pass_llllllrlrrr

theorem pass_llllllrlr : start.l.l.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r pass_llllllrlrl pass_llllllrlrr

theorem pass_llllllrl : start.l.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l pass_llllllrll pass_llllllrlr

theorem pass_llllllrrll : start.l.l.l.l.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_llllllrrlr : start.l.l.l.l.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llllllrrl : start.l.l.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l pass_llllllrrll pass_llllllrrlr

theorem pass_llllllrrrll : start.l.l.l.l.l.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llllllrrrlr : start.l.l.l.l.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllllrrrl : start.l.l.l.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.r.l pass_llllllrrrll pass_llllllrrrlr

theorem pass_llllllrrrr : start.l.l.l.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llllllrrr : start.l.l.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.r pass_llllllrrrl pass_llllllrrrr

theorem pass_llllllrr : start.l.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r pass_llllllrrl pass_llllllrrr

theorem pass_llllllr : start.l.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r pass_llllllrl pass_llllllrr

theorem pass_llllll : start.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l pass_lllllll pass_llllllr
