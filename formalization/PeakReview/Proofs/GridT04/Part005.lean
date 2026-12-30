module

public import PeakReview.Proofs.GridT04.Part004

/-! Terminal root 4, tasks covering leaves 7449 through 8555 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T04Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rrllrr : start.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_rrllr : start.r.r.l.l.r.run = true :=
  Job.join start.r.r.l.l.r pass_rrllrl pass_rrllrr

theorem pass_rrll : start.r.r.l.l.run = true :=
  Job.join start.r.r.l.l pass_rrlll pass_rrllr

theorem pass_rrlrl : start.r.r.l.r.l.run = true := by decide +kernel

theorem pass_rrlrr : start.r.r.l.r.r.run = true := by decide +kernel

theorem pass_rrlr : start.r.r.l.r.run = true :=
  Job.join start.r.r.l.r pass_rrlrl pass_rrlrr

theorem pass_rrl : start.r.r.l.run = true :=
  Job.join start.r.r.l pass_rrll pass_rrlr

theorem pass_rrrl : start.r.r.r.l.run = true := by decide +kernel

theorem pass_rrrr : start.r.r.r.r.run = true := by decide +kernel

theorem pass_rrr : start.r.r.r.run = true :=
  Job.join start.r.r.r pass_rrrl pass_rrrr

theorem pass_rr : start.r.r.run = true :=
  Job.join start.r.r pass_rrl pass_rrr

theorem pass_r : start.r.run = true :=
  Job.join start.r pass_rl pass_rr

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 4) 144 (StatePeaks.termRoot 4) = true := by
  rw [← term_verify]
  exact pass_root
