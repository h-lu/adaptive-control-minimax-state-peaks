module

public import PeakReview.Proofs.GridT02.Part001

/-! Terminal root 2, tasks covering leaves 2908 through 3896 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T02Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rrlll : start.r.r.l.l.l.run = true := by decide +kernel

theorem pass_rrllr : start.r.r.l.l.r.run = true := by decide +kernel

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

theorem checked : verifyTree (StatePeaks.termNode 2) 144 (StatePeaks.termRoot 2) = true := by
  rw [← term_verify]
  exact pass_root
