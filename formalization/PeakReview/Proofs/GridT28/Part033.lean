module

public import PeakReview.Proofs.GridT28.Part032

/-! Terminal root 28, tasks covering leaves 48780 through 49565 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rrllrrrr : start.r.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_rrllrrr : start.r.r.l.l.r.r.r.run = true :=
  Job.join start.r.r.l.l.r.r.r pass_rrllrrrl pass_rrllrrrr

theorem pass_rrllrr : start.r.r.l.l.r.r.run = true :=
  Job.join start.r.r.l.l.r.r pass_rrllrrl pass_rrllrrr

theorem pass_rrllr : start.r.r.l.l.r.run = true :=
  Job.join start.r.r.l.l.r pass_rrllrl pass_rrllrr

theorem pass_rrll : start.r.r.l.l.run = true :=
  Job.join start.r.r.l.l pass_rrlll pass_rrllr

theorem pass_rrlr : start.r.r.l.r.run = true := by decide +kernel

theorem pass_rrl : start.r.r.l.run = true :=
  Job.join start.r.r.l pass_rrll pass_rrlr

theorem pass_rrr : start.r.r.r.run = true := by decide +kernel

theorem pass_rr : start.r.r.run = true :=
  Job.join start.r.r pass_rrl pass_rrr

theorem pass_r : start.r.run = true :=
  Job.join start.r pass_rl pass_rr

theorem pass_root : start.run = true :=
  Job.join start pass_l pass_r

theorem checked : verifyTree (StatePeaks.termNode 28) 144 (StatePeaks.termRoot 28) = true := by
  rw [← term_verify]
  exact pass_root
