module

public import PeakReview.Proofs.GridT30.Part000

/-! Terminal root 30, tasks covering leaves 1469 through 2964 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T30Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrrrr : start.l.l.l.r.r.r.r.r.run = true := by decide +kernel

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

theorem pass_llrll : start.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llrlrl : start.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llrlrrl : start.l.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llrlrrr : start.l.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llrlrr : start.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.r.l.r.r pass_llrlrrl pass_llrlrrr

theorem pass_llrlr : start.l.l.r.l.r.run = true :=
  Job.join start.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : start.l.l.r.l.run = true :=
  Job.join start.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrrlll : start.l.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llrrllr : start.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrll : start.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.l.l pass_llrrlll pass_llrrllr
