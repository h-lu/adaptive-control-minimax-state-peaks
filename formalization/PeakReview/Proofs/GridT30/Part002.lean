module

public import PeakReview.Proofs.GridT30.Part001

/-! Terminal root 30, tasks covering leaves 2965 through 4410 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T30Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrlr : start.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrl : start.l.l.r.r.l.run = true :=
  Job.join start.l.l.r.r.l pass_llrrll pass_llrrlr

theorem pass_llrrrll : start.l.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llrrrlr : start.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrl : start.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.l pass_llrrrll pass_llrrrlr

theorem pass_llrrrrll : start.l.l.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llrrrrlr : start.l.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrrl : start.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.r.l pass_llrrrrll pass_llrrrrlr

theorem pass_llrrrrr : start.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llrrrr : start.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.r.r.r.r pass_llrrrrl pass_llrrrrr

theorem pass_llrrr : start.l.l.r.r.r.run = true :=
  Job.join start.l.l.r.r.r pass_llrrrl pass_llrrrr

theorem pass_llrr : start.l.l.r.r.run = true :=
  Job.join start.l.l.r.r pass_llrrl pass_llrrr

theorem pass_llr : start.l.l.r.run = true :=
  Job.join start.l.l.r pass_llrl pass_llrr

theorem pass_ll : start.l.l.run = true :=
  Job.join start.l.l pass_lll pass_llr
