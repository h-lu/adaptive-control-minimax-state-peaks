module

public import PeakReview.Proofs.GridT15.Part019

/-! Terminal root 15, tasks covering leaves 29313 through 30840 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrllll : start.l.l.l.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrrlllr : start.l.l.l.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrrlll : start.l.l.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.l.l.l pass_lllrrllll pass_lllrrlllr

theorem pass_lllrrllrl : start.l.l.l.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrrllrr : start.l.l.l.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrrllr : start.l.l.l.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.r.r.l.l.r pass_lllrrllrl pass_lllrrllrr

theorem pass_lllrrll : start.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.l.l pass_lllrrlll pass_lllrrllr

theorem pass_lllrrlr : start.l.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrl : start.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.l pass_lllrrll pass_lllrrlr

theorem pass_lllrrr : start.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrr : start.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.r pass_lllrrl pass_lllrrr

theorem pass_lllr : start.l.l.l.r.run = true :=
  Job.join start.l.l.l.r pass_lllrl pass_lllrr

theorem pass_lll : start.l.l.l.run = true :=
  Job.join start.l.l.l pass_llll pass_lllr
