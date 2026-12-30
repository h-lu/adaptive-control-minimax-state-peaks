module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 25, tasks covering leaves 1 through 1346 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T25Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 25,144,termRoot 25⟩

theorem pass_lllllll : start.l.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllllr : start.l.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llllll : start.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l pass_lllllll pass_llllllr

theorem pass_lllllr : start.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lllll : start.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l pass_llllll pass_lllllr

theorem pass_llllrl : start.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrrllll : start.l.l.l.l.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llllrrlllr : start.l.l.l.l.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llllrrlll : start.l.l.l.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.l.l pass_llllrrllll pass_llllrrlllr
