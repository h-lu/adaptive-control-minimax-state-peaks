module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 28, tasks covering leaves 1 through 1421 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 28,144,termRoot 28⟩

theorem pass_lllllll : start.l.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllllrl : start.l.l.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllllrrl : start.l.l.l.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrr : start.l.l.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llllllrr : start.l.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r pass_llllllrrl pass_llllllrrr

theorem pass_llllllr : start.l.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r pass_llllllrl pass_llllllrr

theorem pass_llllll : start.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l pass_lllllll pass_llllllr

theorem pass_lllllrl : start.l.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrl : start.l.l.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrll : start.l.l.l.l.l.r.r.r.l.l.run = true := by decide +kernel
