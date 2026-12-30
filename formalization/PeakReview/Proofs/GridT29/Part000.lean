module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 29, tasks covering leaves 1 through 1392 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T29Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 29,144,termRoot 29⟩

theorem pass_lllll : start.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllrl : start.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrr : start.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llllr : start.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r pass_llllrl pass_llllrr

theorem pass_llll : start.l.l.l.l.run = true :=
  Job.join start.l.l.l.l pass_lllll pass_llllr

theorem pass_lllrl : start.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrr : start.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllr : start.l.l.l.r.run = true :=
  Job.join start.l.l.l.r pass_lllrl pass_lllrr

theorem pass_lll : start.l.l.l.run = true :=
  Job.join start.l.l.l pass_llll pass_lllr

theorem pass_llrll : start.l.l.r.l.l.run = true := by decide +kernel
