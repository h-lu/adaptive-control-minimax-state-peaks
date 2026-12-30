module

public import PeakReview.Proofs.GridT28.Part000

/-! Terminal root 28, tasks covering leaves 1422 through 2887 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlr : start.l.l.l.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrl : start.l.l.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l pass_lllllrrrll pass_lllllrrrlr

theorem pass_lllllrrrr : start.l.l.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrr : start.l.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r pass_lllllrrrl pass_lllllrrrr

theorem pass_lllllrr : start.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r pass_lllllrrl pass_lllllrrr

theorem pass_lllllr : start.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r pass_lllllrl pass_lllllrr

theorem pass_lllll : start.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l pass_llllll pass_lllllr

theorem pass_llllrll : start.l.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llllrlrl : start.l.l.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llllrlrr : start.l.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llllrlr : start.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.l.r pass_llllrlrl pass_llllrlrr

theorem pass_llllrl : start.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.l pass_llllrll pass_llllrlr

theorem pass_llllrrll : start.l.l.l.l.r.r.l.l.run = true := by decide +kernel
