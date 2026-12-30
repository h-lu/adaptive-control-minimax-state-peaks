module

public import PeakReview.Proofs.GridT15.Part020

/-! Terminal root 15, tasks covering leaves 30841 through 32329 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrllllll : start.l.l.r.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llrlllllrllll : start.l.l.r.l.l.l.l.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrlllllrlllr : start.l.l.r.l.l.l.l.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrlllllrlll : start.l.l.r.l.l.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r.l.l.l pass_llrlllllrllll pass_llrlllllrlllr

theorem pass_llrlllllrllr : start.l.l.r.l.l.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlllllrll : start.l.l.r.l.l.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r.l.l pass_llrlllllrlll pass_llrlllllrllr

theorem pass_llrlllllrlr : start.l.l.r.l.l.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_llrlllllrl : start.l.l.r.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r.l pass_llrlllllrll pass_llrlllllrlr

theorem pass_llrlllllrrlll : start.l.l.r.l.l.l.l.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llrlllllrrllr : start.l.l.r.l.l.l.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlllllrrll : start.l.l.r.l.l.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.r.l.l.l.l.l.r.r.l.l pass_llrlllllrrlll pass_llrlllllrrllr
