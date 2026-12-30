module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 26, tasks covering leaves 1 through 1519 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T26Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 26,144,termRoot 26⟩

theorem pass_llll : start.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrl : start.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrrl : start.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllrrr : start.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrr : start.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.r pass_lllrrl pass_lllrrr

theorem pass_lllr : start.l.l.l.r.run = true :=
  Job.join start.l.l.l.r pass_lllrl pass_lllrr

theorem pass_lll : start.l.l.l.run = true :=
  Job.join start.l.l.l pass_llll pass_lllr

theorem pass_llrll : start.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llrlrl : start.l.l.r.l.r.l.run = true := by decide +kernel
