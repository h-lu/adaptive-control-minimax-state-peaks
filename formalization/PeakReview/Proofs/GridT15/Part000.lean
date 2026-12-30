module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 15, tasks covering leaves 1 through 1425 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 15,144,termRoot 15⟩

theorem pass_lllllllllll : start.l.l.l.l.l.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllllllllr : start.l.l.l.l.l.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llllllllll : start.l.l.l.l.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.l.l.l pass_lllllllllll pass_llllllllllr

theorem pass_lllllllllr : start.l.l.l.l.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lllllllll : start.l.l.l.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.l.l pass_llllllllll pass_lllllllllr

theorem pass_llllllllrll : start.l.l.l.l.l.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llllllllrlrlll : start.l.l.l.l.l.l.l.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llllllllrlrllr : start.l.l.l.l.l.l.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llllllllrlrll : start.l.l.l.l.l.l.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.l.r.l.r.l.l pass_llllllllrlrlll pass_llllllllrlrllr

theorem pass_llllllllrlrlr : start.l.l.l.l.l.l.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llllllllrlrl : start.l.l.l.l.l.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.l.r.l.r.l pass_llllllllrlrll pass_llllllllrlrlr

theorem pass_llllllllrlrr : start.l.l.l.l.l.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llllllllrlr : start.l.l.l.l.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.l.r.l.r pass_llllllllrlrl pass_llllllllrlrr

theorem pass_llllllllrl : start.l.l.l.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.l.r.l pass_llllllllrll pass_llllllllrlr

theorem pass_llllllllrr : start.l.l.l.l.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llllllllr : start.l.l.l.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.l.r pass_llllllllrl pass_llllllllrr

theorem pass_llllllll : start.l.l.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.l pass_lllllllll pass_llllllllr
