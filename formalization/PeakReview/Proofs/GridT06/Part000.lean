module

public import PeakReview.Proofs.GridTermNode
public import PeakReview.Proofs.GridJobs

/-! Terminal root 6, tasks covering leaves 1 through 1544 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T06Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def start : Job (Frame 9) := ⟨termNode 6,144,termRoot 6⟩

theorem pass_lll : start.l.l.l.run = true := by decide +kernel

theorem pass_llrl : start.l.l.r.l.run = true := by decide +kernel

theorem pass_llrrl : start.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llrrr : start.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llrr : start.l.l.r.r.run = true :=
  Job.join start.l.l.r.r pass_llrrl pass_llrrr

theorem pass_llr : start.l.l.r.run = true :=
  Job.join start.l.l.r pass_llrl pass_llrr

theorem pass_ll : start.l.l.run = true :=
  Job.join start.l.l pass_lll pass_llr

theorem pass_lrll : start.l.r.l.l.run = true := by decide +kernel

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr

theorem pass_lrrll : start.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lrrlr : start.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lrrl : start.l.r.r.l.run = true :=
  Job.join start.l.r.r.l pass_lrrll pass_lrrlr
