module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 30, tasks covering leaves 1 through 1468 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T30Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 30,144,termRoot 30⟩

theorem pass_llll : start.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrll : start.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrlr : start.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrl : start.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l pass_lllrll pass_lllrlr

theorem pass_lllrrl : start.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllrrrl : start.l.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllrrrrl : start.l.l.l.r.r.r.r.l.run = true := by decide +kernel
