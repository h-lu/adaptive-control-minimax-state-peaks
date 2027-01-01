module

public import PeakReview.PlanarProof.SignedCases.M22.Block00
public import PeakReview.PlanarProof.SignedCases.M22.Block01
public import PeakReview.PlanarProof.SignedCases.M22.Block02

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m22_0 : Sheet.Closed (Middle.strong (Directions.config 22 0)) :=
  m22_0t

theorem m22_4 : Sheet.Closed (Middle.strong (Directions.config 22 4)) :=
  m22_4t

theorem m22_8 : Sheet.Closed (Middle.strong (Directions.config 22 8)) :=
  m22_8t

theorem m22_12 : Sheet.Closed (Middle.strong (Directions.config 22 12)) :=
  m22_12t

theorem m22_20 : Sheet.Closed (Middle.strong (Directions.config 22 20)) :=
  m22_20t

theorem m22_28 : Sheet.Closed (Middle.strong (Directions.config 22 28)) :=
  (Sheet.Clear.join 4 20205 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 14640 (Sheet.Clear.join 4 14750 (Sheet.Clear.join 4 10768 (Sheet.Clear.join 5 9993 m22_28tllllll m22_28tlllllr) m22_28tllllr) m22_28tlllr) m22_28tllr) m22_28tlr) m22_28tr)

theorem m22_32 : Sheet.Closed (Middle.strong (Directions.config 22 32)) :=
  m22_32t

theorem m22_40 : Sheet.Closed (Middle.strong (Directions.config 22 40)) :=
  (Sheet.Clear.join 4 19289 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 17329 (Sheet.Clear.join 4 12921 (Sheet.Clear.join 4 9080 (Sheet.Clear.join 20 3841 m22_40tllllll m22_40tlllllr) m22_40tllllr) m22_40tlllr) m22_40tllr) m22_40tlr) m22_40tr)

theorem m22_48 : Sheet.Closed (Middle.strong (Directions.config 22 48)) :=
  m22_48t

theorem m22_52 : Sheet.Closed (Middle.strong (Directions.config 22 52)) :=
  m22_52t

theorem m22_56 : Sheet.Closed (Middle.strong (Directions.config 22 56)) :=
  m22_56t

theorem m22_60 : Sheet.Closed (Middle.strong (Directions.config 22 60)) :=
  (Sheet.Clear.join 4 18316 m22_60tl m22_60tr)

theorem testm22 : Middle.StrongCovered 22 := by
  intro j hj
  fin_cases j
  · exact m22_0
  · contradiction
  · contradiction
  · contradiction
  · exact m22_4
  · contradiction
  · contradiction
  · contradiction
  · exact m22_8
  · contradiction
  · contradiction
  · contradiction
  · exact m22_12
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m22_20
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m22_28
  · contradiction
  · contradiction
  · contradiction
  · exact m22_32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m22_40
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m22_48
  · contradiction
  · contradiction
  · contradiction
  · exact m22_52
  · contradiction
  · contradiction
  · contradiction
  · exact m22_56
  · contradiction
  · contradiction
  · contradiction
  · exact m22_60
  · contradiction
  · contradiction
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
