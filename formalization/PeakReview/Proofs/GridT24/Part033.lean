module

public import PeakReview.Proofs.GridT24.Part032

/-! Terminal root 24, tasks covering leaves 48399 through 49898 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlllrrllrrrlrr : start.l.l.r.l.l.l.r.r.l.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llrlllrrllrrrlr : start.l.l.r.l.l.l.r.r.l.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l.r.r.r.l.r pass_llrlllrrllrrrlrl pass_llrlllrrllrrrlrr

theorem pass_llrlllrrllrrrl : start.l.l.r.l.l.l.r.r.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l.r.r.r.l pass_llrlllrrllrrrll pass_llrlllrrllrrrlr

theorem pass_llrlllrrllrrrr : start.l.l.r.l.l.l.r.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llrlllrrllrrr : start.l.l.r.l.l.l.r.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l.r.r.r pass_llrlllrrllrrrl pass_llrlllrrllrrrr

theorem pass_llrlllrrllrr : start.l.l.r.l.l.l.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l.r.r pass_llrlllrrllrrl pass_llrlllrrllrrr

theorem pass_llrlllrrllr : start.l.l.r.l.l.l.r.r.l.l.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l.r pass_llrlllrrllrl pass_llrlllrrllrr

theorem pass_llrlllrrll : start.l.l.r.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l pass_llrlllrrlll pass_llrlllrrllr

theorem pass_llrlllrrlrl : start.l.l.r.l.l.l.r.r.l.r.l.run = true := by decide +kernel

theorem pass_llrlllrrlrr : start.l.l.r.l.l.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llrlllrrlr : start.l.l.r.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.r pass_llrlllrrlrl pass_llrlllrrlrr

theorem pass_llrlllrrl : start.l.l.r.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l pass_llrlllrrll pass_llrlllrrlr

theorem pass_llrlllrrrl : start.l.l.r.l.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llrlllrrrr : start.l.l.r.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llrlllrrr : start.l.l.r.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.r pass_llrlllrrrl pass_llrlllrrrr

theorem pass_llrlllrr : start.l.l.r.l.l.l.r.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r pass_llrlllrrl pass_llrlllrrr

theorem pass_llrlllr : start.l.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.r.l.l.l.r pass_llrlllrl pass_llrlllrr

theorem pass_llrlll : start.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.r.l.l.l pass_llrllll pass_llrlllr
