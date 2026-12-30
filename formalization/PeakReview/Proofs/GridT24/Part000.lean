module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 24, tasks covering leaves 1 through 1287 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 24,144,termRoot 24⟩

theorem pass_llllllll : start.l.l.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lllllllrll : start.l.l.l.l.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllllllrlrl : start.l.l.l.l.l.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllllrlrr : start.l.l.l.l.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrlr : start.l.l.l.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.r pass_lllllllrlrl pass_lllllllrlrr

theorem pass_lllllllrl : start.l.l.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l pass_lllllllrll pass_lllllllrlr

theorem pass_lllllllrrl : start.l.l.l.l.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllllrrr : start.l.l.l.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllllllrr : start.l.l.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r pass_lllllllrrl pass_lllllllrrr

theorem pass_lllllllr : start.l.l.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r pass_lllllllrl pass_lllllllrr

theorem pass_lllllll : start.l.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l pass_llllllll pass_lllllllr

theorem pass_llllllrl : start.l.l.l.l.l.l.r.l.run = true := by decide +kernel
