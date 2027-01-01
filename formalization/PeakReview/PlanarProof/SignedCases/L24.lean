module

public import PeakReview.PlanarProof.SignedCases.L24.Block00
public import PeakReview.PlanarProof.SignedCases.L24.Block01

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem l24_0 : Sheet.Closed (Long.sheet true (Directions.config 24 0)) :=
  l24_0t

theorem l24_1 : Sheet.Closed (Long.sheet true (Directions.config 24 1)) :=
  l24_1t

theorem l24_3 : Sheet.Closed (Long.sheet true (Directions.config 24 3)) :=
  l24_3t

theorem l24_4 : Sheet.Closed (Long.sheet true (Directions.config 24 4)) :=
  l24_4t

theorem l24_6 : Sheet.Closed (Long.sheet true (Directions.config 24 6)) :=
  l24_6t

theorem l24_7 : Sheet.Closed (Long.sheet true (Directions.config 24 7)) :=
  l24_7t

theorem l24_11 : Sheet.Closed (Long.sheet true (Directions.config 24 11)) :=
  l24_11t

theorem l24_15 : Sheet.Closed (Long.sheet true (Directions.config 24 15)) :=
  l24_15t

theorem l24_20 : Sheet.Closed (Long.sheet true (Directions.config 24 20)) :=
  l24_20t

theorem l24_22 : Sheet.Closed (Long.sheet true (Directions.config 24 22)) :=
  l24_22t

theorem l24_30 : Sheet.Closed (Long.sheet true (Directions.config 24 30)) :=
  l24_30t

theorem l24_31 : Sheet.Closed (Long.sheet true (Directions.config 24 31)) :=
  l24_31t

theorem l24_32 : Sheet.Closed (Long.sheet true (Directions.config 24 32)) :=
  l24_32t

theorem l24_33 : Sheet.Closed (Long.sheet true (Directions.config 24 33)) :=
  l24_33t

theorem l24_41 : Sheet.Closed (Long.sheet true (Directions.config 24 41)) :=
  l24_41t

theorem l24_43 : Sheet.Closed (Long.sheet true (Directions.config 24 43)) :=
  l24_43t

theorem l24_48 : Sheet.Closed (Long.sheet true (Directions.config 24 48)) :=
  l24_48t

theorem l24_52 : Sheet.Closed (Long.sheet true (Directions.config 24 52)) :=
  l24_52t

theorem l24_56 : Sheet.Closed (Long.sheet true (Directions.config 24 56)) :=
  l24_56t

theorem l24_57 : Sheet.Closed (Long.sheet true (Directions.config 24 57)) :=
  l24_57t

theorem l24_59 : Sheet.Closed (Long.sheet true (Directions.config 24 59)) :=
  l24_59t

theorem l24_60 : Sheet.Closed (Long.sheet true (Directions.config 24 60)) :=
  l24_60t

theorem l24_62 : Sheet.Closed (Long.sheet true (Directions.config 24 62)) :=
  l24_62t

theorem l24_63 : Sheet.Closed (Long.sheet true (Directions.config 24 63)) :=
  l24_63t

theorem testl24 : Long.Covered 24 := by
  intro j hj
  fin_cases j
  · exact l24_0
  · exact l24_1
  · contradiction
  · exact l24_3
  · exact l24_4
  · contradiction
  · exact l24_6
  · exact l24_7
  · contradiction
  · contradiction
  · contradiction
  · exact l24_11
  · contradiction
  · contradiction
  · contradiction
  · exact l24_15
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact l24_20
  · contradiction
  · exact l24_22
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact l24_30
  · exact l24_31
  · exact l24_32
  · exact l24_33
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact l24_41
  · contradiction
  · exact l24_43
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact l24_48
  · contradiction
  · contradiction
  · contradiction
  · exact l24_52
  · contradiction
  · contradiction
  · contradiction
  · exact l24_56
  · exact l24_57
  · contradiction
  · exact l24_59
  · exact l24_60
  · contradiction
  · exact l24_62
  · exact l24_63

end StatePeaks.Proof.PlanarProof.SignedCases
