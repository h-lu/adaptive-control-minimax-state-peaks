module

public import PeakReview.PlanarProof.LongReal
public import PeakReview.PlanarProof.SignedCases.L0
public import PeakReview.PlanarProof.SignedCases.L1
public import PeakReview.PlanarProof.SignedCases.L2
public import PeakReview.PlanarProof.SignedCases.L3
public import PeakReview.PlanarProof.SignedCases.L4
public import PeakReview.PlanarProof.SignedCases.L5
public import PeakReview.PlanarProof.SignedCases.L6
public import PeakReview.PlanarProof.SignedCases.L7
public import PeakReview.PlanarProof.SignedCases.M8
public import PeakReview.PlanarProof.SignedCases.M9
public import PeakReview.PlanarProof.SignedCases.M10
public import PeakReview.PlanarProof.SignedCases.M11
public import PeakReview.PlanarProof.SignedCases.M12
public import PeakReview.PlanarProof.SignedCases.M13
public import PeakReview.PlanarProof.SignedCases.M14
public import PeakReview.PlanarProof.SignedCases.M15
public import PeakReview.PlanarProof.SignedCases.M16
public import PeakReview.PlanarProof.SignedCases.M17
public import PeakReview.PlanarProof.SignedCases.M18
public import PeakReview.PlanarProof.SignedCases.M19
public import PeakReview.PlanarProof.SignedCases.M20
public import PeakReview.PlanarProof.SignedCases.M21
public import PeakReview.PlanarProof.SignedCases.M22
public import PeakReview.PlanarProof.SignedCases.M23
public import PeakReview.PlanarProof.SignedCases.L24
public import PeakReview.PlanarProof.SignedCases.L25
public import PeakReview.PlanarProof.SignedCases.L26
public import PeakReview.PlanarProof.SignedCases.L27
public import PeakReview.PlanarProof.SignedCases.L28
public import PeakReview.PlanarProof.SignedCases.L29
public import PeakReview.PlanarProof.SignedCases.L30
public import PeakReview.PlanarProof.SignedCases.L31

/-! All four terminal domains. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem terminal : Claim.terminal := by
  apply terminal_of_sheets
  intro i
  fin_cases i
  · exact testl0
  · exact testl1
  · exact testl2
  · exact testl3
  · exact testl4
  · exact testl5
  · exact testl6
  · exact testl7
  · exact testm8
  · exact testm9
  · exact testm10
  · exact testm11
  · exact testm12
  · exact testm13
  · exact testm14
  · exact testm15
  · exact testm16
  · exact testm17
  · exact testm18
  · exact testm19
  · exact testm20
  · exact testm21
  · exact testm22
  · exact testm23
  · exact testl24
  · exact testl25
  · exact testl26
  · exact testl27
  · exact testl28
  · exact testl29
  · exact testl30
  · exact testl31

end StatePeaks.Proof.PlanarProof.SignedCases
