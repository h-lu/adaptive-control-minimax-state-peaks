module

public import PeakReview.Proofs.GridT24.Part034

/-! Terminal root 24, tasks covering leaves 51424 through 52836 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlrrllr : start.l.l.r.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrrll : start.l.l.r.l.r.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.l pass_llrlrrlll pass_llrlrrllr

theorem pass_llrlrrlrlllll : start.l.l.r.l.r.r.l.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llrlrrlrllllr : start.l.l.r.l.r.r.l.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llrlrrlrllll : start.l.l.r.l.r.r.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l.l.l.l pass_llrlrrlrlllll pass_llrlrrlrllllr

theorem pass_llrlrrlrlllrl : start.l.l.r.l.r.r.l.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llrlrrlrlllrr : start.l.l.r.l.r.r.l.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llrlrrlrlllr : start.l.l.r.l.r.r.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l.l.l.r pass_llrlrrlrlllrl pass_llrlrrlrlllrr

theorem pass_llrlrrlrlll : start.l.l.r.l.r.r.l.r.l.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l.l.l pass_llrlrrlrllll pass_llrlrrlrlllr

theorem pass_llrlrrlrllr : start.l.l.r.l.r.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrrlrll : start.l.l.r.l.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l.l pass_llrlrrlrlll pass_llrlrrlrllr

theorem pass_llrlrrlrlrll : start.l.l.r.l.r.r.l.r.l.r.l.l.run = true := by decide +kernel
