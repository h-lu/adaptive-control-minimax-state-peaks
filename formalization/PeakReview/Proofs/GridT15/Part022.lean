module

public import PeakReview.Proofs.GridT15.Part021

/-! Terminal root 15, tasks covering leaves 32330 through 33899 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrlr : start.l.l.r.l.l.l.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llrlllllrrl : start.l.l.r.l.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r.r.l pass_llrlllllrrll pass_llrlllllrrlr

theorem pass_llrlllllrrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llrlllllrrrr : start.l.l.r.l.l.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llrlllllrrr : start.l.l.r.l.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r.r.r pass_llrlllllrrrl pass_llrlllllrrrr

theorem pass_llrlllllrr : start.l.l.r.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r.r pass_llrlllllrrl pass_llrlllllrrr

theorem pass_llrlllllr : start.l.l.r.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r pass_llrlllllrl pass_llrlllllrr

theorem pass_llrlllll : start.l.l.r.l.l.l.l.l.run = true :=
  Job.join start.l.l.r.l.l.l.l.l pass_llrllllll pass_llrlllllr

theorem pass_llrllllrl : start.l.l.r.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llrllllrr : start.l.l.r.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llrllllr : start.l.l.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.r.l.l.l.l.r pass_llrllllrl pass_llrllllrr

theorem pass_llrllll : start.l.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.r.l.l.l.l pass_llrlllll pass_llrllllr

theorem pass_llrlllr : start.l.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrlll : start.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.r.l.l.l pass_llrllll pass_llrlllr

theorem pass_llrllrlll : start.l.l.r.l.l.r.l.l.l.run = true := by decide +kernel
