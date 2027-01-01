module

public import PeakReview.PlanarProof.SignedCases.M10.Block00
public import PeakReview.PlanarProof.SignedCases.M10.Block01

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m10_0 : Sheet.Closed (Middle.strong (Directions.config 10 0)) :=
  m10_0t

theorem m10_2 : Sheet.Closed (Middle.strong (Directions.config 10 2)) :=
  m10_2t

theorem m10_10 : Sheet.Closed (Middle.strong (Directions.config 10 10)) :=
  (Sheet.Clear.join 4 16815 (Sheet.Clear.join 5 14057 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 4 10828 (Sheet.Clear.join 4 7231 m10_10tlllll m10_10tllllr) m10_10tlllr) m10_10tllr) m10_10tlr) m10_10tr)

theorem m10_16 : Sheet.Closed (Middle.strong (Directions.config 10 16)) :=
  m10_16t

theorem m10_18 : Sheet.Closed (Middle.strong (Directions.config 10 18)) :=
  m10_18t

theorem m10_26 : Sheet.Closed (Middle.strong (Directions.config 10 26)) :=
  m10_26t

theorem m10_32 : Sheet.Closed (Middle.strong (Directions.config 10 32)) :=
  m10_32t

theorem m10_40 : Sheet.Closed (Middle.strong (Directions.config 10 40)) :=
  m10_40t

theorem m10_42 : Sheet.Closed (Middle.strong (Directions.config 10 42)) :=
  m10_42t

theorem m10_48 : Sheet.Closed (Middle.strong (Directions.config 10 48)) :=
  m10_48t

theorem m10_56 : Sheet.Closed (Middle.strong (Directions.config 10 56)) :=
  m10_56t

theorem m10_58 : Sheet.Closed (Middle.strong (Directions.config 10 58)) :=
  m10_58t

theorem testm10 : Middle.StrongCovered 10 := by
  intro j hj
  fin_cases j
  · exact m10_0
  · contradiction
  · exact m10_2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m10_10
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m10_16
  · contradiction
  · exact m10_18
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m10_26
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m10_32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m10_40
  · contradiction
  · exact m10_42
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m10_48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m10_56
  · contradiction
  · exact m10_58
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
