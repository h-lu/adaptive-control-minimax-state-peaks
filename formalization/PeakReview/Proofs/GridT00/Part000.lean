module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 0, tasks covering leaves 1 through 1514 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T00Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 0,144,termRoot 0⟩

theorem pass_llll : start.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrll : start.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrlr : start.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrl : start.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l pass_lllrll pass_lllrlr

theorem pass_lllrr : start.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllr : start.l.l.l.r.run = true :=
  Job.join start.l.l.l.r pass_lllrl pass_lllrr

theorem pass_lll : start.l.l.l.run = true :=
  Job.join start.l.l.l pass_llll pass_lllr

theorem pass_llrll : start.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llrlr : start.l.l.r.l.r.run = true := by decide +kernel

theorem pass_llrl : start.l.l.r.l.run = true :=
  Job.join start.l.l.r.l pass_llrll pass_llrlr
