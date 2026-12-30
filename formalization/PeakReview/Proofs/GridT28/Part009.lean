module

public import PeakReview.Proofs.GridT28.Part008

/-! Terminal root 28, tasks covering leaves 13033 through 14579 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrllrl : start.l.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_llrllrrl : start.l.l.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llrllrrrlll : start.l.l.r.l.l.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llrllrrrllr : start.l.l.r.l.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrllrrrll : start.l.l.r.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.l.l.r.r.r.l.l pass_llrllrrrlll pass_llrllrrrllr

theorem pass_llrllrrrlr : start.l.l.r.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrllrrrl : start.l.l.r.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.r.l.l.r.r.r.l pass_llrllrrrll pass_llrllrrrlr

theorem pass_llrllrrrr : start.l.l.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llrllrrr : start.l.l.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.r.l.l.r.r.r pass_llrllrrrl pass_llrllrrrr

theorem pass_llrllrr : start.l.l.r.l.l.r.r.run = true :=
  Job.join start.l.l.r.l.l.r.r pass_llrllrrl pass_llrllrrr

theorem pass_llrllr : start.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.r.l.l.r pass_llrllrl pass_llrllrr

theorem pass_llrll : start.l.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.l pass_llrlll pass_llrllr

theorem pass_llrlrlll : start.l.l.r.l.r.l.l.l.run = true := by decide +kernel
